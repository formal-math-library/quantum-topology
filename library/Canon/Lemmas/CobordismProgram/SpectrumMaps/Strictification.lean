import Canon.Lemmas.CobordismProgram.SpectrumMaps.FreeSpectrum
import Canon.Lemmas.HigherCat.Suspension

/-!
# Coherent maps of spectra as strict maps

The spectrum whose level `n` is the space of maps from the free spectrum at the level `n` to `F`
receives a strict map from `X` for every homotopy coherent map from `X` to `F`, and every
coherent map is obtained in exactly one way, by restricting the family that evaluates at the
cells without coordinates.

## Main definitions

* `CobordismProgram.strictSpectrum F`: the spectrum of maps out of the free spectra.
* `CobordismProgram.evalFamily F`: its evaluation, a coherent map to `F`.
* `CobordismProgram.strictifyEquiv`: strict maps into it are the coherent maps into `F`.
* `CobordismProgram.strictUnit F`: the strict map from `F`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismProgram

namespace CoherentSpectrumMap

variable {A B F : SSet.Spectrum.{u}} {L : SSet.{u}}

/-- A family pulled back along a map of the levels that depends on the parameter, commutes with
suspension and keeps base points. -/
noncomputable def sourceAlong (φ : ∀ q, A.X q ⊗ L ⟶ B.X q)
    (hbase : ∀ q k (κ : L.obj k), (φ q).app k (baseAt A q k, κ) = baseAt B q k)
    (hσ : ∀ q k (x : (A.X q).obj k) (κ : L.obj k) e,
      (φ (q + 1)).app k ((A.σ q).app k (x, e), κ) = (B.σ q).app k ((φ q).app k (x, κ), e))
    (c : CoherentSpectrumMap B F L) : CoherentSpectrumMap A F L :=
  ofApply (fun q => lift (φ q) (snd _ _) ≫ c.app q)
    (fun q => (lift (φ q) (snd _ _) ▷ Δ[1] ▷ Δ[1]) ≫ c.homotopy q)
    (fun q k κ => (congrArg (fun x => (c.app q).app k (x, κ)) (hbase q k κ)).trans
      (app_base_apply c q k κ))
    (fun q k x κ e => (homotopy_zero_apply c q k _ κ e).trans
      (congrArg (fun y => (c.app (q + 1)).app k (y, κ)) (hσ q k x κ e)).symm)
    (fun q k _ κ e => homotopy_one_apply c q k _ κ e)
    (fun q k κ e h => (congrArg (fun x => (c.homotopy q).app k (((x, κ), e), h))
      (hbase q k κ)).trans (homotopy_base_apply c q k κ e h))
    fun q k _ κ _ h he => homotopy_boundary_apply c q k _ κ he h

/-- The family that is constant at the base points. -/
noncomputable def baseFamily (A F : SSet.Spectrum.{u}) (L : SSet.{u}) :
    CoherentSpectrumMap A F L :=
  ofApply (fun q => toUnit _ ≫ F.base q) (fun q => toUnit _ ≫ F.base (q + 1))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun q k _ _ e => (σ_base_apply F q k e).symm)
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl

end CoherentSpectrumMap

open CoherentSpectrumMap FreeSpectrum
open HigherCat (genericSimplex point_obj_ext)

variable (F : SSet.Spectrum.{u})

/-- The level `n` of the strict spectrum of `F`. -/
noncomputable abbrev strictLevel (n : ℕ) : SSet.{u} :=
  coherentMapsSpace (FreeSpectrum.obj n) F

/-- Putting a coordinate in front, on the levels of free spectra. -/
def consSimplex {n q : ℕ} {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj k) :
    (level.{u} (n + 1) q).obj k → (level.{u} n q).obj k :=
  Quot.map (Option.map fun w => ⟨Cube.cons e w.1, n.le_succ.trans w.2⟩)
    fun _ _ h => h.optionMap _ fun _ hw => hw.cons e

/-- Putting a coordinate in front is natural. -/
theorem map_consSimplex {n q : ℕ} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (e : (Δ[1] : SSet.{u}).obj k) (z : (level.{u} (n + 1) q).obj k) :
    (level n q).map θ (consSimplex e z) =
      consSimplex ((Δ[1] : SSet.{u}).map θ e) ((level (n + 1) q).map θ z) := by
  obtain ⟨_ | w⟩ := z
  · rfl
  · exact congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext (Cube.map_cons θ e w.1))

/-- The coordinate `e` put in front, as a map of the levels depending on a parameter. -/
noncomputable def consMap (n q : ℕ) {L : SSet.{u}} (e : L ⟶ Δ[1]) :
    level (n + 1) q ⊗ L ⟶ level n q where
  app k := ↾fun p : (level.{u} (n + 1) q).obj k × L.obj k => consSimplex (e.app k p.2) p.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (congrArg (fun t => consSimplex t ((level (n + 1) q).map θ p.1))
      (NatTrans.naturality_apply e θ p.2)).trans (map_consSimplex θ (e.app k p.2) p.1).symm

/-- Pulling a family back along a coordinate in front. -/
noncomputable def shiftFamily {n : ℕ} {L : SSet.{u}} (e : L ⟶ Δ[1])
    (c : CoherentSpectrumMap (FreeSpectrum.obj n) F L) :
    CoherentSpectrumMap (FreeSpectrum.obj (n + 1)) F L :=
  sourceAlong (A := FreeSpectrum.obj (n + 1)) (B := FreeSpectrum.obj n) (fun q => consMap n q e)
    (fun _ _ _ => rfl)
    (fun q k z κ t => by
      obtain ⟨_ | w⟩ := z
      · rfl
      · exact congrArg (fun v => Quot.mk _ (some v))
          (Subtype.ext (Cube.cons_snoc w.2 (e.app k κ) w.1 t))) c

/-- A coordinate in front that is an end sends every simplex to the base point. -/
theorem consSimplex_of_mem {n q : ℕ} {k : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) (z : (level.{u} (n + 1) q).obj k) :
    consSimplex e z = Quot.mk _ none := by
  obtain ⟨_ | w⟩ := z
  · rfl
  · exact cell_eq_base _ (isBoundary_cons_of_mem w.2 w.1 he)

/-- The suspension of the strict spectrum: pulling back along the coordinate in front. -/
noncomputable def strictσ (n : ℕ) : strictLevel F n ⊗ Δ[1] ⟶ strictLevel F (n + 1) where
  app k := ↾fun p : CoherentSpectrumMap (FreeSpectrum.obj n) F (SSet.stdSimplex.obj k.unop) ×
      (Δ[1] : SSet.{u}).obj k =>
    shiftFamily F ((SSet.yonedaEquiv (n := k.unop)).symm p.2) p.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    have h : (SSet.yonedaEquiv (n := l.unop)).symm ((Δ[1] : SSet.{u}).map θ p.2) =
        SSet.stdSimplex.map θ.unop ≫ (SSet.yonedaEquiv (n := k.unop)).symm p.2 :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop p.2).symm
    change shiftFamily F ((SSet.yonedaEquiv (n := l.unop)).symm ((Δ[1] : SSet.{u}).map θ p.2))
        (p.1.precomp (SSet.stdSimplex.map θ.unop)) =
      (shiftFamily F ((SSet.yonedaEquiv (n := k.unop)).symm p.2) p.1).precomp
        (SSet.stdSimplex.map θ.unop)
    rw [h]
    exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The base point of a level of the strict spectrum. -/
noncomputable def strictBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ strictLevel F n where
  app k := ↾fun _ =>
    (baseFamily (FreeSpectrum.obj n) F (SSet.stdSimplex.obj k.unop) : (strictLevel F n).obj k)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The **strict spectrum** of `F`: its level `n` is the space of maps from the free spectrum at
the level `n`, the structure map puts the coordinate in front. -/
noncomputable def strictSpectrum : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (strictLevel F) (strictBase F) (strictσ F)
  (fun n => by
    ext k ⟨_, e⟩
    exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)
  (fun n => by
    ext k ⟨c, ⟨e, he⟩⟩
    have hmem : ∀ (m : SimplexCategoryᵒᵖ) (κ : (SSet.stdSimplex.obj k.unop : SSet.{u}).obj m),
        ((SSet.yonedaEquiv (n := k.unop)).symm e).app m κ ∈
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun m κ => by
      obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map s.op he
    refine ext_apply (fun q m z κ => ?_) fun q m z κ t h => ?_
    · exact (congrArg (fun y => (CoherentSpectrumMap.app c q).app m (y, κ))
        (consSimplex_of_mem (hmem m κ) z)).trans (app_base_apply c q m κ)
    · exact (congrArg (fun y => (CoherentSpectrumMap.homotopy c q).app m (((y, κ), t), h))
        (consSimplex_of_mem (hmem m κ) z)).trans (homotopy_base_apply c q m κ t h))

/-- The cell without coordinates at the identity parameter. -/
abbrev topCell (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (level.{u} n n ⊗ SSet.stdSimplex.obj k.unop).obj k :=
  (cell le_rfl (Cube.empty n k), genericSimplex k)

/-- The **evaluation family** of the strict spectrum, at the cells without coordinates. -/
noncomputable def evalFamily :
    CoherentSpectrumMap (strictSpectrum F) F (SSet.stdSimplex.obj ⦋0⦌) :=
  ofApply
    (fun n =>
      { app := fun k => ↾fun p : CoherentSpectrumMap (FreeSpectrum.obj n) F
            (SSet.stdSimplex.obj k.unop) × (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj k =>
          (p.1.app n).app k (topCell n k)
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun p => ?_
          exact (congrArg (fun w => (p.1.app n).app l (cell le_rfl w, _))
            (Cube.eq_empty (Cube.map θ (Cube.empty n k))).symm).trans
            (NatTrans.naturality_apply (p.1.app n) θ (topCell n k)) })
    (fun n =>
      { app := fun k => ↾fun p : ((CoherentSpectrumMap (FreeSpectrum.obj n) F
            (SSet.stdSimplex.obj k.unop) × (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj k) ×
              (Δ[1] : SSet.{u}).obj k) × (Δ[1] : SSet.{u}).obj k =>
          (p.1.1.1.homotopy n).app k ((topCell n k, p.1.2), p.2)
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun p => ?_
          exact (congrArg (fun w => (p.1.1.1.homotopy n).app l
              (((cell le_rfl w, _), (Δ[1] : SSet.{u}).map θ p.1.2), (Δ[1] : SSet.{u}).map θ p.2))
            (Cube.eq_empty (Cube.map θ (Cube.empty n k))).symm).trans
            (NatTrans.naturality_apply (p.1.1.1.homotopy n) θ
              (((topCell n k, p.1.2), p.2) : (((level.{u} n n ⊗ SSet.stdSimplex.obj k.unop) ⊗
                Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)) })
    (fun n k κ => rfl)
    (fun n k c κ e => by
      refine (homotopy_zero_apply c n k _ _ e).trans ?_
      refine congrArg (fun w => (CoherentSpectrumMap.app c (n + 1)).app k (w, genericSimplex k)) ?_
      refine congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext (funext fun i => ?_))
      have hi : i.1 = n := by have := i.2.1; have := i.2.2; omega
      simp only [Cube.snoc, Cube.cons]
      rw [dif_pos hi, dif_pos hi]
      exact (SSet.yonedaEquiv.apply_symm_apply e).symm)
    (fun n k c _ e => homotopy_one_apply c n k _ _ e)
    (fun n k _ e h => rfl)
    fun n k c _ e h he => homotopy_boundary_apply c n k _ _ he h

variable {F} {X : SSet.Spectrum.{u}}

/-- The iterated suspensions of a simplex, on the level `q` of a free spectrum. -/
def iterateSimplex (X : SSet.Spectrum.{u}) {n : ℕ} (q : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (X.X n).obj k) : (level.{u} n q).obj k → (X.X q).obj k :=
  Quot.lift (fun a => a.elim (baseAt X q k) fun w => iterate X x q w.2 w.1) (by
    rintro _ _ ⟨rfl, w, rfl, hw⟩
    exact iterate_boundary X x q w.2 w.1 hw)

/-- The iterated suspensions of a simplex, as a map depending on a parameter. -/
noncomputable def iterateMap {n : ℕ} (q : ℕ) {L : SSet.{u}} (x : L ⟶ X.X n) :
    level n q ⊗ L ⟶ X.X q where
  app k := ↾fun p : (level.{u} n q).obj k × L.obj k => iterateSimplex X q (x.app k p.2) p.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨⟨_ | w⟩, κ⟩ := p
    · exact NatTrans.naturality_apply (X.base q) θ PUnit.unit
    · exact (congrArg (fun y => iterate X y q w.2 (Cube.map θ w.1))
        (NatTrans.naturality_apply x θ κ)).trans (map_iterate X θ (x.app k κ) q w.2 w.1).symm

/-- The family on a free spectrum given by a simplex and a family on the spectrum. -/
noncomputable def simplexFamily {n : ℕ} {L : SSet.{u}} (x : L ⟶ X.X n)
    (f : CoherentSpectrumMap X F L) : CoherentSpectrumMap (FreeSpectrum.obj n) F L :=
  sourceAlong (A := FreeSpectrum.obj n) (B := X) (fun q => iterateMap q x) (fun _ _ _ => rfl)
    (fun q k z κ e => by
      obtain ⟨_ | w⟩ := z
      · exact (σ_base_apply X q k e).symm
      · exact iterate_snoc X (x.app k κ) w.2 w.1 e) f

/-- The **strict map of a coherent map**. -/
noncomputable def strictify (f : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌)) :
    X ⟶ strictSpectrum F :=
  SSet.Spectrum.Hom.mk
  (fun n =>
    { app := fun k => ↾fun x => (simplexFamily ((SSet.yonedaEquiv (n := k.unop)).symm x)
        (f.precomp (SSet.stdSimplex.isTerminalObj₀.from _)) : (strictLevel F n).obj k)
      naturality := fun k l θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have h : (SSet.yonedaEquiv (n := l.unop)).symm ((X.X n).map θ x) =
            SSet.stdSimplex.map θ.unop ≫ (SSet.yonedaEquiv (n := k.unop)).symm x :=
          (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm
        change simplexFamily ((SSet.yonedaEquiv (n := l.unop)).symm ((X.X n).map θ x)) _ =
          (simplexFamily ((SSet.yonedaEquiv (n := k.unop)).symm x) _).precomp
            (SSet.stdSimplex.map θ.unop)
        rw [h]
        refine ext_apply (fun q m z κ => ?_) fun q m z κ e t => ?_
        · exact congrArg (fun a => (f.app q).app m (_, a)) (point_obj_ext _ _)
        · exact congrArg (fun a => (f.homotopy q).app m (((_, a), e), t)) (point_obj_ext _ _) })
  (fun n => by
    ext k
    refine ext_apply (fun q m z κ => ?_) fun q m z κ e t => ?_
    · have h : iterateSimplex X q
          (((SSet.yonedaEquiv (n := k.unop)).symm (baseAt X n k)).app m κ) z = baseAt X q m := by
        have h0 : ((SSet.yonedaEquiv (n := k.unop)).symm (baseAt X n k)).app m κ =
            baseAt X n m := by
          obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
          exact (NatTrans.naturality_apply (X.base n) s.op PUnit.unit).symm
        rw [h0]
        obtain ⟨_ | w⟩ := z
        · rfl
        · exact iterate_base X q w.2 w.1
      exact (congrArg (fun y => (f.app q).app m (y, _)) h).trans (app_base_apply f q m _)
    · have h : iterateSimplex X q
          (((SSet.yonedaEquiv (n := k.unop)).symm (baseAt X n k)).app m κ) z = baseAt X q m := by
        have h0 : ((SSet.yonedaEquiv (n := k.unop)).symm (baseAt X n k)).app m κ =
            baseAt X n m := by
          obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
          exact (NatTrans.naturality_apply (X.base n) s.op PUnit.unit).symm
        rw [h0]
        obtain ⟨_ | w⟩ := z
        · rfl
        · exact iterate_base X q w.2 w.1
      exact (congrArg (fun y => (f.homotopy q).app m (((y, _), e), t)) h).trans
        (homotopy_base_apply f q m _ e t))
  (fun n => by
    ext k ⟨x, e⟩
    have hx : ∀ (m : SimplexCategoryᵒᵖ) (κ : (SSet.stdSimplex.obj k.unop : SSet.{u}).obj m)
        (q : ℕ) (z : (level.{u} (n + 1) q).obj m),
        iterateSimplex X q
          (((SSet.yonedaEquiv (n := k.unop)).symm ((X.σ n).app k (x, e))).app m κ) z =
          iterateSimplex X q (((SSet.yonedaEquiv (n := k.unop)).symm x).app m κ)
            (consSimplex (((SSet.yonedaEquiv (n := k.unop)).symm e).app m κ) z) := fun m κ q z => by
      obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
      obtain ⟨_ | w⟩ := z
      · rfl
      · exact (congrArg (fun y => iterate X y q w.2 w.1)
          (NatTrans.naturality_apply (X.σ n) s.op
            ((x, e) : (X.X n ⊗ Δ[1] : SSet.{u}).obj k)).symm).trans
          (iterate_σ X _ _ q w.2 w.1)
    refine ext_apply (fun q m z κ => ?_) fun q m z κ t h => ?_
    · exact congrArg (fun y => (f.app q).app m (y, _)) (hx m κ q z)
    · exact congrArg (fun y => (f.homotopy q).app m (((y, _), t), h)) (hx m κ q z))

/-- The value of an iterated suspension in the strict spectrum at the cell without coordinates
is the value at the cell of the coordinates. -/
theorem eval_iterate : ∀ (d : ℕ) {n q : ℕ} (h : n ≤ q), n + d = q →
    ∀ {k : SimplexCategoryᵒᵖ} (c : (strictLevel F n).obj k) (w : Cube.{u} n q k),
    ((CoherentSpectrumMap.app
        (iterate (strictSpectrum F) c q h w : (strictLevel F q).obj k) q).app k (topCell q k) =
      (CoherentSpectrumMap.app c q).app k (cell h w, genericSimplex k)) ∧
    ∀ e t, (CoherentSpectrumMap.homotopy
        (iterate (strictSpectrum F) c q h w : (strictLevel F q).obj k) q).app k
          ((topCell q k, e), t) =
      (CoherentSpectrumMap.homotopy c q).app k (((cell h w, genericSimplex k), e), t) := by
  intro d
  induction d with
  | zero =>
    intro n q h hd k c w
    obtain rfl : n = q := by omega
    obtain rfl := Cube.eq_empty w
    refine ⟨congrArg (fun c' : (strictLevel F n).obj k =>
      (CoherentSpectrumMap.app c' n).app k (topCell n k))
        (iterate_self (strictSpectrum F) c h _), fun e t => ?_⟩
    exact congrArg (fun c' : (strictLevel F n).obj k =>
      (CoherentSpectrumMap.homotopy c' n).app k ((topCell n k, e), t))
        (iterate_self (strictSpectrum F) c h _)
  | succ d ih =>
    intro n q h hd k c w
    have hlt : n < q := by omega
    have h1 : iterate (strictSpectrum F) c q h w =
        iterate (strictSpectrum F) (((strictSpectrum F).σ n).app k (c, w ⟨n, le_rfl, hlt⟩)) q
          (Nat.succ_le_of_lt hlt) w.tail :=
      (congrArg (iterate (strictSpectrum F) c q h) (Cube.cons_tail hlt w).symm).trans
        (iterate_σ (strictSpectrum F) c _ q (Nat.succ_le_of_lt hlt) w.tail).symm
    obtain ⟨ih₁, ih₂⟩ := ih (Nat.succ_le_of_lt hlt) (by omega)
      ((((strictSpectrum F).σ n).app k (c, w ⟨n, le_rfl, hlt⟩)) : (strictLevel F (n + 1)).obj k)
      w.tail
    have h2 : consSimplex (((SSet.yonedaEquiv (n := k.unop)).symm
        (w ⟨n, le_rfl, hlt⟩)).app k (genericSimplex k)) (cell (Nat.succ_le_of_lt hlt) w.tail) =
        cell h w := by
      refine congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext ?_)
      exact (congrArg (fun t => Cube.cons t w.tail) (SSet.yonedaEquiv.apply_symm_apply _)).trans
        (Cube.cons_tail hlt w)
    refine ⟨((congrArg (fun c' : (strictLevel F q).obj k =>
        (CoherentSpectrumMap.app c' q).app k (topCell q k)) h1).trans ih₁).trans
          (congrArg (fun z => (CoherentSpectrumMap.app c q).app k (z, genericSimplex k)) h2),
      fun e t => ((congrArg (fun c' : (strictLevel F q).obj k =>
        (CoherentSpectrumMap.homotopy c' q).app k ((topCell q k, e), t)) h1).trans (ih₂ e t)).trans
          (congrArg (fun z => (CoherentSpectrumMap.homotopy c q).app k
              (((z, genericSimplex k), e), t)) h2)⟩

/-- The strict map of a coherent map restricts the evaluation to that map. -/
theorem source_strictify (f : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌)) :
    source (strictify f) (evalFamily F) = f := by
  refine ext_apply (fun n k x κ => ?_) fun n k x κ e h => ?_
  · refine congrArg (fun p => (f.app n).app k p) (Prod.ext ?_ (point_obj_ext _ _))
    exact (iterate_self X _ le_rfl _).trans (SSet.yonedaEquiv.apply_symm_apply x)
  · refine congrArg (fun p => (f.homotopy n).app k ((p, e), h))
      (Prod.ext ?_ (point_obj_ext _ _))
    exact (iterate_self X _ le_rfl _).trans (SSet.yonedaEquiv.apply_symm_apply x)

/-- A strict map is the strict map of its restricted evaluation. -/
theorem strictify_source (g : X ⟶ strictSpectrum F) :
    strictify (source g (evalFamily F)) = g := by
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  ext k x
  have hg : ∀ (m : SimplexCategoryᵒᵖ) (s : k ⟶ m),
      (g.app n).app m ((X.X n).map s x) =
        (strictLevel F n).map s ((g.app n).app k x) := fun m s =>
    NatTrans.naturality_apply (g.app n) s x
  refine ext_apply (fun q m z κ => ?_) fun q m z κ e t => ?_
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
    obtain ⟨_ | w⟩ := z
    · exact (congrArg (fun c => (CoherentSpectrumMap.app (c : (strictLevel F q).obj m) q).app m
        (topCell q m)) (hom_base_apply g q m)).trans
        (app_base_apply ((g.app n).app k x : (strictLevel F n).obj k) q m _).symm
    · refine (congrArg (fun c => (CoherentSpectrumMap.app (c : (strictLevel F q).obj m) q).app m
        (topCell q m)) ((hom_iterate X g _ q w.2 w.1).trans
          (congrArg (fun c => iterate (strictSpectrum F) c q w.2 w.1) (hg m s.op)))).trans ?_
      refine (eval_iterate (q - n) w.2 (by have := w.2; omega) _ w.1).1.trans ?_
      exact congrArg (fun a => (CoherentSpectrumMap.app
        ((g.app n).app k x : (strictLevel F n).obj k) q).app m (_, a))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s))
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective κ
    obtain ⟨_ | w⟩ := z
    · exact (congrArg (fun c => (CoherentSpectrumMap.homotopy (c : (strictLevel F q).obj m) q).app m
        ((topCell q m, e), t)) (hom_base_apply g q m)).trans
        (homotopy_base_apply ((g.app n).app k x : (strictLevel F n).obj k) q m _ e t).symm
    · refine (congrArg
        (fun c => (CoherentSpectrumMap.homotopy (c : (strictLevel F q).obj m) q).app m
        ((topCell q m, e), t)) ((hom_iterate X g _ q w.2 w.1).trans
          (congrArg (fun c => iterate (strictSpectrum F) c q w.2 w.1) (hg m s.op)))).trans ?_
      refine ((eval_iterate (q - n) w.2 (by have := w.2; omega) _ w.1).2 e t).trans ?_
      exact congrArg (fun a => (CoherentSpectrumMap.homotopy
        ((g.app n).app k x : (strictLevel F n).obj k) q).app m (((_, a), e), t))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s))

/-- **Strict maps into the strict spectrum are the coherent maps.** -/
noncomputable def strictifyEquiv :
    (X ⟶ strictSpectrum F) ≃ CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌) :=
  ⟨fun g => source g (evalFamily F), strictify, strictify_source, source_strictify⟩

variable (F)

/-- The strict map from a spectrum to its strict spectrum. -/
noncomputable def strictUnit : F ⟶ strictSpectrum F :=
  strictify (coherentMapsSpace.ofHom (𝟙 F))

/-- The strict spectrum is functorial. -/
noncomputable def strictMap {F' : SSet.Spectrum.{u}} (g : F ⟶ F') :
    strictSpectrum F ⟶ strictSpectrum F' :=
  SSet.Spectrum.Hom.mk (fun n => coherentMapsSpace.map (FreeSpectrum.obj n) g)
  (fun n => by
    ext k
    exact ext_apply (fun q m _ _ => hom_base_apply g q m)
      fun q m _ _ _ _ => hom_base_apply g (q + 1) m)
  (fun n => by
    ext k ⟨c, e⟩
    exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)

/-- Evaluation is natural. -/
theorem source_strictMap {F' : SSet.Spectrum.{u}} (g : F ⟶ F') :
    source (strictMap F g) (evalFamily F') = (evalFamily F).postcomp g :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The evaluation of the strict map from `F` is the identity. -/
theorem source_strictUnit :
    source (strictUnit F) (evalFamily F) = coherentMapsSpace.ofHom (𝟙 F) :=
  source_strictify _

end CobordismProgram
