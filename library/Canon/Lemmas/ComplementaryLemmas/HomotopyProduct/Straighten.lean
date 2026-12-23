import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Basic

/-!
# Homotopies of families of squares in an H-space

The laws of a module over an `E∞`-ring hold up to homotopies that need not respect base points.
In an H-space this does no harm: a homotopy between families of squares that is constant on the
boundary of each square, at every time, can be replaced by one that takes the unit as value there
(`homotopicWith_of_homotopy`).  The proof moves squares along a loop in the H-space of functions of
the parameter of the family.  The same holds in the spaces of an infinite loop sequence
(`homotopicWith_of_loopSequence`).
-/

open scoped Topology unitInterval Topology.Homotopy
open DeltaGeneratedQuillen GenLoop

noncomputable section

namespace ComplementaryLemmas.HomotopyProduct

universe u v

section FunctionSpace

variable {T : Type v} [TopologicalSpace T] (B : Set T) (Y : Type u) [TopologicalSpace Y]

/-- The space of maps that are constant on `B`, with the compact-open topology. -/
abbrev ConstOn : Type max u v := {φ : C(T, Y) // ∀ t ∈ B, ∀ t' ∈ B, φ t = φ t'}

variable [LocallyCompactSpace T]

variable {B Y} in
/-- A homotopy of maps of `Y`, applied to the values of maps that are constant on `B`. -/
def constOnHomotopy {f₀ f₁ : C(Y, Y)} {y : Y} (h : f₀.HomotopyRel f₁ {y})
    {F₀ F₁ : C(ConstOn B Y, ConstOn B Y)} (h₀ : ∀ φ t, (F₀ φ).1 t = f₀ (φ.1 t))
    (h₁ : ∀ φ t, (F₁ φ).1 t = f₁ (φ.1 t)) (e : ConstOn B Y) (he : ∀ t, e.1 t = y) :
    F₀.HomotopyRel F₁ {e} where
  toFun p := ⟨⟨fun t => h (p.1, p.2.1 t), by fun_prop⟩, fun t ht t' ht' =>
    congrArg (fun x => h (p.1, x)) (p.2.2 t ht t' ht')⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun q : (I × ConstOn B Y) × T => h (q.1.1, q.1.2.1 q.2)
    fun_prop
  map_zero_left φ := Subtype.ext (ContinuousMap.ext fun t =>
    (h.apply_zero _).trans (h₀ φ t).symm)
  map_one_left φ := Subtype.ext (ContinuousMap.ext fun t => (h.apply_one _).trans (h₁ φ t).symm)
  prop' τ φ hφ := Subtype.ext (ContinuousMap.ext fun t =>
    (h.eq_fst τ (show φ.1 t = y from hφ ▸ he t)).trans (h₀ φ t).symm)

variable [HSpace Y]

/-- The maps to an H-space that are constant on `B` form an H-space. -/
@[reducible]
def constOnHSpace : HSpace (ConstOn B Y) where
  hmul := ⟨fun p => ⟨HSpace.hmul.comp (p.1.1.prodMk p.2.1), fun t ht t' ht' =>
      congrArg HSpace.hmul (Prod.ext (p.1.2 t ht t' ht') (p.2.2 t ht t' ht'))⟩, by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun q : (ConstOn B Y × ConstOn B Y) × T =>
      HSpace.hmul (q.1.1.1 q.2, q.1.2.1 q.2)
    fun_prop⟩
  e := ⟨.const T HSpace.e, fun _ _ _ _ => rfl⟩
  hmul_e_e := Subtype.ext (ContinuousMap.ext fun _ => HSpace.hmul_e_e)
  eHmul := constOnHomotopy HSpace.eHmul (fun _ _ => rfl) (fun _ _ => rfl) _ fun _ => rfl
  hmulE := constOnHomotopy HSpace.hmulE (fun _ _ => rfl) (fun _ _ => rfl) _ fun _ => rfl

end FunctionSpace

section Squares

variable {Y : Type u} [TopologicalSpace Y]

/-- The maps of cubes that take the value `y` where the last two coordinates lie on the boundary,
and do not depend on the other coordinates where these lie on the boundary. -/
def IsSquareFamily {n : ℕ} (y : Y) (f : C(Fin (n + 1 + 2) → I, Y)) : Prop :=
  (∀ v, (fun i => v (i.natAdd (n + 1))) ∈ Cube.boundary (Fin 2) → f v = y) ∧
    ∀ v w, (fun i => v (i.castAdd 2)) ∈ Cube.boundary (Fin (n + 1)) →
      (fun i => w (i.castAdd 2)) ∈ Cube.boundary (Fin (n + 1)) →
        (∀ i : Fin 2, v (i.natAdd (n + 1)) = w (i.natAdd (n + 1))) → f v = f w

variable [HSpace Y]

/-- In an H-space, a homotopy between families of squares that is constant on the boundary of each
square can be replaced by one that takes the unit as value there. -/
theorem homotopicWith_of_homotopy {n : ℕ} {f₀ f₁ : C(Fin (n + 1 + 2) → I, Y)}
    (h₀ : IsSquareFamily HSpace.e f₀) (h₁ : IsSquareFamily HSpace.e f₁)
    (K : C((I × (Fin 2 → I)) × (Fin (n + 1) → I), Y))
    (hK₀ : ∀ t s, K ((0, s), t) = f₀ (Fin.append t s))
    (hK₁ : ∀ t s, K ((1, s), t) = f₁ (Fin.append t s))
    (hs : ∀ τ t, ∀ s ∈ Cube.boundary (Fin 2), K ((τ, s), t) = K ((τ, 0), t))
    (ht : ∀ τ s, ∀ t ∈ Cube.boundary (Fin (n + 1)), ∀ t' ∈ Cube.boundary (Fin (n + 1)),
      K ((τ, s), t) = K ((τ, s), t')) :
    ContinuousMap.HomotopicWith f₀ f₁ (IsSquareFamily HSpace.e) := by
  let B := Cube.boundary (Fin (n + 1))
  let _ := constOnHSpace B Y
  let κ : C(I × (Fin 2 → I), ConstOn B Y) :=
    ⟨fun p => ⟨K.curry p, fun t h t' h' => ht _ _ t h t' h'⟩, by fun_prop⟩
  have hκ (τ : I) (f : C(Fin (n + 1 + 2) → I, Y)) (h : IsSquareFamily HSpace.e f)
      (hf : ∀ t s, K ((τ, s), t) = f (Fin.append t s)) (s : Fin 2 → I)
      (hs : s ∈ Cube.boundary (Fin 2)) : κ (τ, s) = HSpace.e :=
    Subtype.ext (ContinuousMap.ext fun t => (hf t s).trans (h.1 _ (by
      rwa [show (fun i => Fin.append t s (i.natAdd (n + 1))) = s from
        funext fun i => Fin.append_right t s i])))
  let p₀ : Ω^ (Fin 2) (ConstOn B Y) HSpace.e := ⟨⟨fun s => κ (0, s), by fun_prop⟩, hκ 0 f₀ h₀ hK₀⟩
  let p₁ : Ω^ (Fin 2) (ConstOn B Y) HSpace.e := ⟨⟨fun s => κ (1, s), by fun_prop⟩, hκ 1 f₁ h₁ hK₁⟩
  let L : Path (HSpace.e : ConstOn B Y) HSpace.e :=
    { toFun := fun τ => κ (τ, 0)
      continuous_toFun := by fun_prop
      source' := p₀.2 0 ⟨0, .inl rfl⟩
      target' := p₁.2 0 ⟨0, .inl rfl⟩ }
  have hL : AlongPath L p₀ p₁ := ⟨κ, fun _ => rfl, fun _ => rfl, fun τ s h =>
    Subtype.ext (ContinuousMap.ext fun t => hs τ t s h)⟩
  obtain ⟨J⟩ : Homotopic p₀ p₁ :=
    (Quotient.exact ((transport_eq_self L _).symm.trans (transport_eq_of_alongPath hL))).symm
  refine ⟨⟨⟨⟨fun r => (J (r.1, fun i => r.2 (i.natAdd (n + 1)))).1 fun i => r.2 (i.castAdd 2),
    by fun_prop⟩, fun v => ?_, fun v => ?_⟩, fun τ => ⟨fun v hv => ?_, fun v w hv hw h => ?_⟩⟩⟩
  · exact (DFunLike.congr_fun (congrArg Subtype.val (J.apply_zero _)) _).trans
      ((hK₀ _ _).trans (congrArg f₀ Fin.append_castAdd_natAdd))
  · exact (DFunLike.congr_fun (congrArg Subtype.val (J.apply_one _)) _).trans
      ((hK₁ _ _).trans (congrArg f₁ Fin.append_castAdd_natAdd))
  · exact DFunLike.congr_fun (congrArg Subtype.val ((J.eq_fst τ hv).trans (p₀.2 _ hv))) _
  · exact ((J (τ, _)).2 _ hv _ hw).trans
      (congrArg (fun s => (J (τ, s)).1 fun i => w (i.castAdd 2)) (funext h))

end Squares

variable {Y : Type u} {Y' : Type v} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}

/-- Families of squares are carried along by a map of the target. -/
theorem IsSquareFamily.comp {y : Y} {y' : Y'} {f : C(Fin (n + 1 + 2) → I, Y)}
    (h : IsSquareFamily y f) (g : C(Y, Y')) (hg : g y = y') : IsSquareFamily y' (g.comp f) :=
  ⟨fun v hv => (congrArg g (h.1 v hv)).trans hg, fun v w hv hw h' => congrArg g (h.2 v w hv hw h')⟩

/-- Homotopies through families of squares are carried along by a map of the target. -/
theorem homotopicWith_comp {y : Y} {y' : Y'} {f₀ f₁ : C(Fin (n + 1 + 2) → I, Y)}
    (h : ContinuousMap.HomotopicWith f₀ f₁ (IsSquareFamily y)) (g : C(Y, Y')) (hg : g y = y') :
    ContinuousMap.HomotopicWith (g.comp f₀) (g.comp f₁) (IsSquareFamily y') :=
  let ⟨K⟩ := h
  ⟨⟨⟨g.comp K.toContinuousMap, fun v => congrArg g (K.apply_zero v),
    fun v => congrArg g (K.apply_one v)⟩, fun τ => (K.prop τ).comp g hg⟩⟩

/-- In a space of an infinite loop sequence, a homotopy between families of squares that is constant
on the boundary of each square can be replaced by one that takes the base point as value there. -/
theorem homotopicWith_of_loopSequence (S : InfiniteLoopSequence.{u}) (i : ℕ)
    {f₀ f₁ : C(Fin (n + 1 + 2) → I, S.space i)}
    (h₀ : IsSquareFamily (S.base i) f₀) (h₁ : IsSquareFamily (S.base i) f₁)
    (K : C((I × (Fin 2 → I)) × (Fin (n + 1) → I), S.space i))
    (hK₀ : ∀ t s, K ((0, s), t) = f₀ (Fin.append t s))
    (hK₁ : ∀ t s, K ((1, s), t) = f₁ (Fin.append t s))
    (hs : ∀ τ t, ∀ s ∈ Cube.boundary (Fin 2), K ((τ, s), t) = K ((τ, 0), t))
    (ht : ∀ τ s, ∀ t ∈ Cube.boundary (Fin (n + 1)), ∀ t' ∈ Cube.boundary (Fin (n + 1)),
      K ((τ, s), t) = K ((τ, s), t')) :
    ContinuousMap.HomotopicWith f₀ f₁ (IsSquareFamily (S.base i)) := by
  let e : C(S.space i, Path (S.base (i + 1)) (S.base (i + 1))) := ⟨S.toLoop i, by fun_prop⟩
  let e' : C(Path (S.base (i + 1)) (S.base (i + 1)), S.space i) := ⟨(S.toLoop i).symm, by fun_prop⟩
  have h := homotopicWith_comp (homotopicWith_of_homotopy (h₀.comp e (S.toLoop_base i))
    (h₁.comp e (S.toLoop_base i)) (e.comp K) (fun t s => congrArg e (hK₀ t s))
    (fun t s => congrArg e (hK₁ t s)) (fun τ t s h => congrArg e (hs τ t s h))
    fun τ s t h t' h' => congrArg e (ht τ s t h t' h')) e'
    ((S.toLoop i).symm_apply_eq.2 (S.toLoop_base i).symm)
  rwa [show e'.comp (e.comp f₀) = f₀ from ContinuousMap.ext fun v =>
    (S.toLoop i).symm_apply_apply _, show e'.comp (e.comp f₁) = f₁ from
      ContinuousMap.ext fun v => (S.toLoop i).symm_apply_apply _] at h

end ComplementaryLemmas.HomotopyProduct
