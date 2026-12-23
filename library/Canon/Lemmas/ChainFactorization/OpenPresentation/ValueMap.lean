/-
Morphisms of extended Calabi–Yau categories commute with the values of cells.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.ChainValue

/-!
# Values of cells and morphisms

A morphism of extended categories commutes with permutations and with the generating discs, hence
with the functionals of discs, with both phases of a list of items and with its value.

## Main results

* `CellList.app_value`, `app_valueChains`: morphisms commute with values.
-/

universe w u v t

namespace ChainFactorization

open IntervalFunctor UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter
  UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  {Φ Ψ : UnitalExtendedCalabiYau.{w, u, v} K L dim} (f : Φ ⟶ Ψ)

/-- A morphism turns the operator `op` into `op'`. -/
def IntervalFunctor.Operator.IsMappedTo {A B : List (L × L)} {p : ℤ} (op : Φ.Operator A B p)
    (op' : Ψ.Operator A B p) : Prop :=
  ∀ (α : List (L × L)) (x : Φ.obj (α ++ A)),
    f.app (α ++ B) (op.app α x) = op'.app α (f.app (α ++ A) x)

/-- A morphism turns a generating disc into the same disc. -/
theorem isMappedTo_discOperator (g : Disc L) :
    (Φ.discOperator g).IsMappedTo f (Ψ.discOperator g) :=
  fun α x => f.app_act g α x

section

variable {A B C : List (L × L)} {p q : ℤ} {op : Φ.Operator A B p} {op' : Ψ.Operator A B p}

/-- A morphism turns composites into composites. -/
theorem IntervalFunctor.Operator.IsMappedTo.comp {op₂ : Φ.Operator B C q}
    {op₂' : Ψ.Operator B C q} (h : op.IsMappedTo f op') (h₂ : op₂.IsMappedTo f op₂') :
    (op.comp op₂).IsMappedTo f (op'.comp op₂') := fun α x =>
  (h₂ α _).trans (congrArg _ (h α x))

/-- A morphism turns whiskered operators into whiskered operators. -/
theorem IntervalFunctor.Operator.IsMappedTo.whisker (h : op.IsMappedTo f op')
    (E : List (L × L)) : (op.whisker E).IsMappedTo f (op'.whisker E) := fun _ _ =>
  (f.app_perm _ _).trans (congrArg _ ((f.app_perm _ _).trans (congrArg _
    ((h _ _).trans (congrArg _ ((f.app_perm _ _).trans (congrArg _ (f.app_perm _ _))))))))

/-- A morphism turns multiples into multiples. -/
theorem IntervalFunctor.Operator.IsMappedTo.scale (h : op.IsMappedTo f op') (c : ℤˣ) :
    (op.scale c).IsMappedTo f (op'.scale c) := fun α x => by
  show f.app _ (c • op.app α x) = c • op'.app α _
  rw [Units.smul_def, map_zsmul, h, Units.smul_def]

/-- The degree may be written otherwise. -/
theorem IntervalFunctor.Operator.IsMappedTo.castDeg {r : ℤ} (h : op.IsMappedTo f op')
    (e : p = r) : (op.castDeg e).IsMappedTo f (op'.castDeg e) :=
  fun α x => h α x

end

/-- A morphism turns the functional of a disc into that of the same disc. -/
theorem isMappedTo_discFunctional : ∀ (M : List L) (hM : M ≠ []),
    (Φ.discFunctional M hM).IsMappedTo f (Ψ.discFunctional M hM)
  | [], hM => absurd rfl hM
  | [_], _ => ((((isMappedTo_discOperator f _).whisker f _).comp f
      (isMappedTo_discOperator f _)).scale f _).castDeg f (by simp [Disc.deg])
  | [_, _], _ => (isMappedTo_discOperator f _).castDeg f (by simp [Disc.deg])
  | _ :: _ :: _ :: _, _ => ((((isMappedTo_discOperator f _).whisker f _).comp f
      (isMappedTo_discOperator f _)).scale f _).castDeg f
        (by simp [Disc.deg]; omega)

/-- A morphism commutes with reorderings of tags. -/
theorem app_relabel {ι : Type t} (lab : ι → L × L) (S T : List ι) (x : Φ.obj (S.map lab)) :
    f.app _ (Φ.relabel lab S T x) = Ψ.relabel lab S T (f.app _ x) := by
  classical
  simp only [IntervalFunctor.relabel]
  split
  · exact f.app_perm _ x
  · simp

/-- A morphism turns the emitter `c` into `c'`. -/
def UnitalExtendedCalabiYau.Emitter.IsMappedTo {ι : Type t} {lab : ι → L × L}
    (c : Emitter Φ lab) (c' : Emitter Ψ lab) : Prop :=
  ∃ h : c'.tags = c.tags, ∀ (S : List ι) (x : Φ.obj (S.map lab)),
    f.app _ (c.app S x) =
      Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) h)) (c'.app S (f.app _ x))

/-- A morphism turns the absorber `c` into `c'`. -/
def UnitalExtendedCalabiYau.Absorber.IsMappedTo {ι : Type t} {lab : ι → L × L}
    (c : Absorber Φ lab) (c' : Absorber Ψ lab) : Prop :=
  ∃ h : c.tags = c'.tags, ∀ (S : List ι) (x : Φ.obj ((S ++ c.tags).map lab)),
    f.app _ (c.app S x) =
      c'.app S (Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) h)) (f.app _ x))

variable {ι : Type t} {lab : ι → L × L}

/-- A morphism commutes with lists of emitters. -/
theorem app_emit : ∀ {cs : List (Emitter Φ lab)} {cs' : List (Emitter Ψ lab)},
    List.Forall₂ (Emitter.IsMappedTo f) cs cs' → ∃ h : emitted cs' = emitted cs,
      ∀ (S : List ι) (x : Φ.obj (S.map lab)), f.app _ (emit cs S x) =
        Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) h))
          (emit cs' S (f.app _ x))
  | [], [], .nil => ⟨rfl, fun S x => by
    erw [Ψ.perm_ofEq_self]
    exact app_relabel f lab _ _ x⟩
  | c :: cs, c' :: cs', .cons ⟨ht, hc⟩ hcs => by
    obtain ⟨hE, ih⟩ := app_emit hcs
    refine ⟨by simp [hE, ht], fun S x => ?_⟩
    rw [emit_cons_apply, emit_cons_apply, app_relabel, hc, ih]
    have gen : ∀ (E U : List ι) (hU : c'.tags = U) (hE : emitted cs' = E)
        (y : Ψ.obj ((S ++ emitted cs').map lab)),
        Ψ.relabel lab ((S ++ E) ++ U) (S ++ (E ++ U))
            (Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => ((S ++ E) ++ T).map lab) hU))
              (c'.app (S ++ E)
                (Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) hE)) y))) =
          Ψ.perm (IntervalPerm.ofEq (show (S ++ (emitted cs' ++ c'.tags)).map lab =
              (S ++ (E ++ U)).map lab by rw [hU, hE]))
            (Ψ.relabel lab ((S ++ emitted cs') ++ c'.tags) (S ++ emitted (c' :: cs'))
              (c'.app (S ++ emitted cs') y)) := by
      rintro _ _ rfl rfl y
      erw [Ψ.perm_ofEq_self, Ψ.perm_ofEq_self, Ψ.perm_ofEq_self]
      rfl
    exact gen _ _ ht hE _

/-- A morphism commutes with lists of absorbers. -/
theorem app_absorb : ∀ {fs : List (Absorber Φ lab)} {fs' : List (Absorber Ψ lab)},
    List.Forall₂ (Absorber.IsMappedTo f) fs fs' → ∃ h : absorbed fs = absorbed fs',
      ∀ (S : List ι) (x : Φ.obj ((S ++ absorbed fs).map lab)), f.app _ (absorb fs S x) =
        absorb fs' S
          (Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) h)) (f.app _ x))
  | [], [], .nil => ⟨rfl, fun S x => by
    erw [Ψ.perm_ofEq_self]
    exact app_relabel f lab _ _ x⟩
  | c :: cs, c' :: cs', .cons ⟨ht, hc⟩ hcs => by
    obtain ⟨hE, ih⟩ := app_absorb hcs
    refine ⟨by simp [hE, ht], fun S x => ?_⟩
    rw [absorb_cons_apply, absorb_cons_apply, hc, ih, app_relabel]
    have gen : ∀ (E U : List ι) (hU : U = c'.tags) (hE : E = absorbed cs')
        (y : Ψ.obj ((S ++ (U ++ E)).map lab)),
        c'.app S (Ψ.perm (IntervalPerm.ofEq (congrArg (fun T => (S ++ T).map lab) hU))
          (absorb cs' (S ++ U) (Ψ.perm (IntervalPerm.ofEq
            (congrArg (fun T => ((S ++ U) ++ T).map lab) hE))
              (Ψ.relabel lab (S ++ (U ++ E)) ((S ++ U) ++ E) y)))) =
          c'.app S (absorb cs' (S ++ c'.tags) (Ψ.relabel lab (S ++ absorbed (c' :: cs'))
            ((S ++ c'.tags) ++ absorbed cs') (Ψ.perm (IntervalPerm.ofEq
              (show (S ++ (U ++ E)).map lab = (S ++ absorbed (c' :: cs')).map lab by
                rw [hU, hE]; rfl)) y))) := by
      rintro _ _ rfl rfl y
      erw [Ψ.perm_ofEq_self, Ψ.perm_ofEq_self, Ψ.perm_ofEq_self]
      rfl
    exact gen _ _ ht hE _

/-- A morphism commutes with two-phase maps. -/
theorem app_phaseMap {cs : List (Emitter Φ lab)} {cs' : List (Emitter Ψ lab)}
    {fs : List (Absorber Φ lab)} {fs' : List (Absorber Ψ lab)}
    (hc : List.Forall₂ (Emitter.IsMappedTo f) cs cs')
    (hf : List.Forall₂ (Absorber.IsMappedTo f) fs fs') (S T : List ι) (x : Φ.obj (S.map lab)) :
    f.app _ (phaseMap cs fs S T x) = phaseMap cs' fs' S T (f.app _ x) := by
  obtain ⟨hE, he⟩ := app_emit f hc
  obtain ⟨hA, ha⟩ := app_absorb f hf
  rw [phaseMap_apply, phaseMap_apply, ha, app_relabel, he]
  have gen : ∀ (E A : List ι) (eE : emitted cs' = E) (eA : A = absorbed fs')
      (y : Ψ.obj ((S ++ emitted cs').map lab)),
      Ψ.perm (IntervalPerm.ofEq (congrArg (fun U => (T ++ U).map lab) eA))
          (Ψ.relabel lab (S ++ E) (T ++ A)
            (Ψ.perm (IntervalPerm.ofEq (congrArg (fun U => (S ++ U).map lab) eE)) y)) =
        Ψ.relabel lab (S ++ emitted cs') (T ++ absorbed fs') y := by
    rintro _ _ rfl rfl y
    simp only [Ψ.perm_ofEq_self]
  rw [gen _ _ hE hA]

/-- A morphism turns the absorption of an operator into that of its image. -/
theorem isMappedTo_ofOperator {A : List (L × L)} {p : ℤ} {op : Φ.Operator A [] p}
    {op' : Ψ.Operator A [] p} (h : op.IsMappedTo f op') (T : List ι) (hT : T.map lab = A) :
    (Absorber.ofOperator op T hT).IsMappedTo f (Absorber.ofOperator op' T hT) :=
  ⟨rfl, fun S x => by
    erw [Ψ.perm_ofEq_self]
    exact (f.app_perm _ _).trans (congrArg _ ((h _ _).trans (congrArg _ (f.app_perm _ _))))⟩

/-- A morphism turns copairings into copairings. -/
theorem isMappedTo_copair (n m : ℕ ⊕ ℕ) (p q : L) :
    (copair Φ n m p q).IsMappedTo f (copair Ψ n m p q) :=
  ⟨rfl, fun S x => by
    erw [Ψ.perm_ofEq_self]
    exact (f.app_perm _ _).trans (congrArg _ ((f.app_act _ _ _).trans (congrArg _
      ((f.app_perm _ _).trans (congrArg _ (app_relabel f _ _ _ x))))))⟩

/-- A morphism turns the values of discs into the values of the same discs. -/
theorem isMappedTo_disc (v : List (ℕ × L)) :
    ((discValues Φ).disc v).IsMappedTo f ((discValues Ψ).disc v) := by
  show (wordAbsorber Φ v).IsMappedTo f (wordAbsorber Ψ v)
  unfold wordAbsorber
  split
  · exact isMappedTo_ofOperator f (fun α x => map_zero _) _ (map_snd_cornerTags v)
  · exact isMappedTo_ofOperator f ((isMappedTo_discFunctional f _ _).castDeg f _) _
      (map_snd_cornerTags v)

/-- A morphism turns the value of a disc without slots into the value of the same disc. -/
theorem isMappedTo_free (a : L) :
    ((discValues Φ).free a).IsMappedTo f ((discValues Ψ).free a) :=
  isMappedTo_ofOperator f (((isMappedTo_discOperator f _).comp f
    (isMappedTo_discFunctional f _ _)).castDeg f _) [] rfl

namespace CellList

variable {α β : OpenClosedBoundary L}

/-- A morphism commutes with the values of cells. -/
theorem app_value (l : CellList α β) (x : Φ.obj (openIntervals α)) :
    f.app (openIntervals β) (l.value (discValues Φ) x) =
      l.value (discValues Ψ) (f.app (openIntervals α) x) := by
  have hc : List.Forall₂ (Emitter.IsMappedTo f) (l.emitters Φ) (l.emitters Ψ) := by
    refine forall₂_filterMap fun z _ => ?_
    cases z with
    | edge a b =>
      simp only [CellItem.emitter]
      cases l.intervalAt b <;> simp [isMappedTo_copair]
    | openOut o b =>
      simp only [CellItem.emitter]
      cases l.intervalAt b <;> simp [isMappedTo_copair]
    | _ => exact Option.Rel.none
  have hf : List.Forall₂ (Absorber.IsMappedTo f) (l.absorbers (discValues Φ))
      (l.absorbers (discValues Ψ)) := by
    refine forall₂_filterMap fun z _ => ?_
    cases z with
    | disc w => exact Option.Rel.some (isMappedTo_disc f _)
    | freeDisc a => exact Option.Rel.some (isMappedTo_free f a)
    | _ => exact Option.Rel.none
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul]
  rw [f.app_perm, app_phaseMap f hc hf, f.app_perm]

end CellList

/-- A morphism commutes with the values of chains. -/
theorem app_valueChains {α β : OpenClosedBoundary L} (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (c : SurfaceChains K dim α β) (x : Φ.obj (openIntervals α)) :
    f.app (openIntervals β) (valueChains Φ hα hβ c x) =
      valueChains Ψ hα hβ c (f.app (openIntervals α) x) := by
  refine LinearMap.congr_fun (f := f.app _ ∘ₗ (valueChains Φ hα hβ).flip x)
    (g := (valueChains Ψ hα hβ).flip (f.app _ x)) (surfaceChains_ext fun l hl => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, valueChains_chainClass _ hα hβ hl,
    l.app_value]

end ChainFactorization
