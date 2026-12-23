import Canon.AlgebraicTopology.SpectralSequence.AtiyahHirzebruch
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Bitwise
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section

universe w v u

open CategoryTheory Limits Opposite

namespace SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}

/-- The fibre of an identity has zero naive homotopy groups. -/
theorem isZero_naive_fiber_id (Y : C) (k : ℤ) :
    IsZero ((S.naive k).obj (S.fiber.obj (Arrow.mk (𝟙 Y)))) := by
  have hmono : ∀ j : ℤ, Mono ((S.naive j).map (S.fiberProj.app (Arrow.mk (𝟙 Y)))) := by
    intro j
    have hE := S.exact_naive_fiber j (𝟙 Y)
    have hδ := (hE.exact 1).epi_f_iff.1 (by
      change Epi ((S.naive (1 + j)).map (𝟙 Y))
      rw [CategoryTheory.Functor.map_id]
      infer_instance)
    exact (hE.exact 2).mono_g_iff.2 hδ
  have hzero : ∀ j : ℤ, (S.naive (1 + j)).map (S.fiberProj.app (Arrow.mk (𝟙 Y))) = 0 := by
    intro j
    exact ((S.exact_naive_fiber j (𝟙 Y)).exact 0).mono_g_iff.1 (by
      change Mono ((S.naive (1 + j)).map (𝟙 Y))
      rw [CategoryTheory.Functor.map_id]
      infer_instance)
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have := hmono (1 + j)
  rw [← cancel_mono ((S.naive (1 + j)).map (S.fiberProj.app (Arrow.mk (𝟙 Y)))), hzero j,
    comp_zero, comp_zero]

/-- The fibre of an isomorphism has zero true homotopy groups (compare it with the fibre
of the identity of `QB`, an Ω-spectrum, whose true groups are its naive ones). -/
theorem isZero_trueHomotopy_fiber_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] (k : ℤ) :
    IsZero ((S.trueHomotopy k).obj (S.fiber.obj (Arrow.mk f))) := by
  have hf : S.stableEquivalence f := S.stableEquivalence_of_isIso_naive f fun _ => inferInstance
  let φ : Arrow.mk f ⟶ Arrow.mk (𝟙 (S.Q.obj B)) :=
    Arrow.homMk (f ≫ S.η.app B) (S.η.app B) (by simp)
  have hφ : S.stableEquivalence (S.fiber.map φ) :=
    S.stableEquivalence_fiber_map φ (S.stableEquivalence.comp_mem _ _ hf (S.stableEquivalence_η B))
      (S.stableEquivalence_η B)
  have hiso : IsIso ((S.trueHomotopy k).map (S.fiber.map φ)) :=
    S.isIso_naive k _ (S.stableEquivalence_Q _ hφ) (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
  have hΩ : S.IsOmegaSpectrum (S.fiber.obj (Arrow.mk (𝟙 (S.Q.obj B)))) :=
    S.isOmegaSpectrum_fiber (S.isOmegaSpectrum_Q B) (S.isOmegaSpectrum_Q B)
  have hc : IsIso ((S.comparison k).app (S.fiber.obj (Arrow.mk (𝟙 (S.Q.obj B))))) :=
    S.isIso_naive k _ (S.stableEquivalence_η _) hΩ (S.isOmegaSpectrum_Q _)
  exact ((isZero_naive_fiber_id (S.Q.obj B) k).of_iso (asIso ((S.comparison k).app _)).symm).of_iso
    (asIso ((S.trueHomotopy k).map (S.fiber.map φ)))

/-- If `X(s) → X(s-1)` is an isomorphism, every page `E_r^{s,t}` of the tower is zero. -/
theorem page_subsingleton_of_isIso (T : FilteredSpectrum C) (r s t : ℤ) (hr : 1 ≤ r)
    (h : IsIso (T.tower.map (homOfLE (by omega : s - 1 ≤ s)).op)) :
    Subsingleton (T.page S r s t hr) := by
  have hle : s - 1 ≤ s := by omega
  have hz : Subsingleton ((S.trueHomotopy (t - s)).obj (T.fiber S s (s - 1))) :=
    AddCommGrpCat.subsingleton_of_isZero
      (isZero_trueHomotopy_fiber_of_isIso (T.tower.map (homOfLE hle).op) _)
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a =>
  induction b using QuotientAddGroup.induction_on with | H b =>
  rw [show a = b from Subtype.ext (Subsingleton.elim _ _)]

/-- `π_k X(s+1-1, s-1) → π_k X(s, s-1)` is onto (it is induced by an identity). -/
theorem surjective_homotopyFiberMap (T : FilteredSpectrum C) (k s : ℤ) :
    Function.Surjective (T.homotopyFiberMap S k (s + 1 - 1) (s - 1) s (s - 1)).hom := by
  have : IsIso (FilteredSpectrum.idxMap (by omega : s - 1 ≤ s + 1 - 1) (by omega : s - 1 ≤ s)
      (by omega) le_rfl) :=
    ⟨FilteredSpectrum.idxMap _ _ (by omega) le_rfl, FilteredSpectrum.idx_hom_ext _ _,
      FilteredSpectrum.idx_hom_ext _ _⟩
  exact (ConcreteCategory.bijective_of_isIso ((S.trueHomotopy k).map ((T.fiberFunctor S).map
    (FilteredSpectrum.idxMap (by omega : s - 1 ≤ s + 1 - 1) (by omega : s - 1 ≤ s) (by omega)
      le_rfl)))).2

/-- `E_1^{s,t}` of a filtered spectrum is `π_{t-s}` of the fibre of `X(s) → X(s-1)`
(`Z_1 = π_{t-s} X(s, s-1)`, `B_1 = 0`). -/
def pageOneEquiv (T : FilteredSpectrum C) (s t : ℤ) :
    T.page S 1 s t ≃+ (S.trueHomotopy (t - s)).obj (T.fiber S s (s - 1)) := by
  have hcyc : T.cycles S 1 s t = ⊤ := by
    exact AddMonoidHom.range_eq_top.2 (surjective_homotopyFiberMap T _ s)
  have hbd : T.boundaries S 1 s t = ⊥ := by
    have e : T.homotopyFiberMap S (t - s) s (s - 1) s (s - 1) = 𝟙 _ := by
      have hid : FilteredSpectrum.idxMap (by omega : s - 1 ≤ s) (by omega : s - 1 ≤ s) le_rfl
          le_rfl = 𝟙 _ := FilteredSpectrum.idx_hom_ext _ _
      simp only [FilteredSpectrum.homotopyFiberMap, hid, CategoryTheory.Functor.map_id]
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => Subtype.ext ?_
    have hy' := AddMonoidHom.mem_ker.1 hy
    rw [AddMonoidHom.comp_apply, e] at hy'
    exact hy'
  exact (QuotientAddGroup.quotientAddEquivOfEq hbd).trans (QuotientAddGroup.quotientBot.trans
    ((AddEquiv.addSubgroupCongr hcyc).trans AddSubgroup.topEquiv))

/-- On an Ω-spectrum the comparison `π̂_k → π_k` is invertible. -/
theorem isIso_comparison_app (k : ℤ) {A : C} (hA : S.IsOmegaSpectrum A) :
    IsIso ((S.comparison k).app A) :=
  S.isIso_naive k _ (S.stableEquivalence_η _) hA (S.isOmegaSpectrum_Q _)

/-- The true loop isomorphism extends the naive one, `c ∘ α⁻¹ = α⁻¹ ∘ c`. -/
theorem comparison_comp_trueLoop (k : ℤ) (Y : C) :
    (S.comparison (1 + k)).app Y ≫ (S.trueLoop k).app Y =
      (S.naiveLoop k).inv.app Y ≫ (S.comparison k).app (S.loop.obj Y) := by
  have : IsIso ((S.loop ⋙ S.trueHomotopy k).map (S.η.app Y)) :=
    S.isIso_naive k _ (S.stableEquivalence_Q _
      (S.stableEquivalence_loop _ (S.stableEquivalence_η Y))) (S.isOmegaSpectrum_Q _)
      (S.isOmegaSpectrum_Q _)
  change (S.naive (1 + k)).map (S.η.app Y) ≫
    ((S.naiveLoop k).inv ≫ Functor.whiskerLeft S.loop (S.comparison k)).app (S.Q.obj Y) ≫
      inv ((S.loop ⋙ S.trueHomotopy k).map (S.η.app Y)) = _
  rw [reassoc_of% (((S.naiveLoop k).inv ≫ Functor.whiskerLeft S.loop (S.comparison k)).naturality
    (S.η.app Y))]
  erw [IsIso.hom_inv_id]
  rw [Category.comp_id]
  rfl

/-- `π_k(g)` on true groups is invertible when it is on naive groups, between
Ω-spectra. -/
theorem isIso_trueHomotopy_map {A B : C} (g : A ⟶ B) (hA : S.IsOmegaSpectrum A)
    (hB : S.IsOmegaSpectrum B) (k : ℤ) (h : IsIso ((S.naive k).map g)) :
    IsIso ((S.trueHomotopy k).map g) := by
  have := isIso_comparison_app k hA
  have := isIso_comparison_app k hB
  have e := (S.comparison k).naturality g
  rw [← IsIso.inv_comp_eq] at e
  rw [← e]
  infer_instance

/-- The connecting map followed by `π_k(p)` is zero, at an Ω-spectrum `Y`. -/
theorem fiberConnecting_comp_fiberProj {X Y : C} (f : X ⟶ Y) (hY : S.IsOmegaSpectrum Y)
    (k : ℤ) :
    S.fiberConnecting k f ≫ (S.trueHomotopy k).map (S.fiberProj.app (Arrow.mk f)) = 0 := by
  have := isIso_comparison_app (1 + k) hY
  rw [← cancel_epi ((S.comparison (1 + k)).app Y), comp_zero]
  have h₀ := (S.exact_naive_fiber k f).toIsComplex.zero 2
  change ((S.naiveLoop k).inv.app Y ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))) ≫
    (S.naive k).map (S.fiberProj.app (Arrow.mk f)) = 0 at h₀
  simp only [HomotopySetting.fiberConnecting, Category.assoc]
  have n₁ := (S.comparison k).naturality (S.fiberIncl.app (Arrow.mk f))
  have n₂ := (S.comparison k).naturality (S.fiberProj.app (Arrow.mk f))
  rw [reassoc_of% (comparison_comp_trueLoop k Y)]
  erw [← reassoc_of% n₁, ← n₂]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (S.comparison k).app X) h₀).trans zero_comp))

/-- `d_r [y] = [δ̃ y]`. -/
theorem differential_toPage (T : FilteredSpectrum C) (r s t : ℤ) (hr : 1 ≤ r)
    (y : (S.trueHomotopy (t - s)).obj (T.fiber S (s + r - 1) (s - 1))) :
    T.differential S r s t hr (T.toPage S r s t hr y) =
      T.toPage S r (s + r) (t + r - 1) hr ((T.boundaryLift S r s t hr) y) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y

/-- `δ̃ ∘ δ̃ = 0` when the stages of the tower are Ω-spectra. -/
theorem boundaryLift_boundaryLift (T : FilteredSpectrum C)
    (hΩ : ∀ n, S.IsOmegaSpectrum (T.tower.obj (op n))) (r s t : ℤ) (hr : 1 ≤ r)
    (y : (S.trueHomotopy (t - s)).obj (T.fiber S (s + r - 1) (s - 1))) :
    T.boundaryLift S r (s + r) (t + r - 1) hr (T.boundaryLift S r s t hr y) = 0 := by
  let f := T.tower.map (homOfLE (by omega : s + r - 1 ≤ s + r + r - 1)).op
  have h₀ := fiberConnecting_comp_fiberProj f (hΩ (s + r - 1)) (t + r - 1 - (s + r))
  obtain ⟨w, hw⟩ : ∃ w, T.boundaryLift S r s t hr y =
      (S.fiberConnecting (t + r - 1 - (s + r)) f).hom w := ⟨_, rfl⟩
  have hz : ((S.trueHomotopy (t + r - 1 - (s + r))).map
      (S.fiberProj.app (Arrow.mk f))).hom ((S.fiberConnecting (t + r - 1 - (s + r)) f).hom w) =
        0 := by
    rw [← AddCommGrpCat.comp_apply, h₀, AddCommGrpCat.zero_apply]
  rw [hw]
  change (eqToHom _ ≫ S.fiberConnecting _ _).hom (((S.trueHomotopy (t + r - 1 - (s + r))).map
    (S.fiberProj.app (Arrow.mk f))).hom ((S.fiberConnecting (t + r - 1 - (s + r)) f).hom w)) = 0
  rw [hz, map_zero]

/-- `d_r ∘ d_r = 0` for a tower of Ω-spectra. -/
theorem differential_differential (T : FilteredSpectrum C)
    (hΩ : ∀ n, S.IsOmegaSpectrum (T.tower.obj (op n))) (r s t : ℤ) (hr : 1 ≤ r)
    (x : T.page S r s t hr) :
    T.differential S r (s + r) (t + r - 1) hr (T.differential S r s t hr x) = 0 := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  obtain ⟨_, y, rfl⟩ := z
  change T.differential S r (s + r) (t + r - 1) hr (T.differential S r s t hr
    (T.toPage S r s t hr y)) = 0
  rw [differential_toPage, differential_toPage, boundaryLift_boundaryLift T hΩ, map_zero]

variable [HasZeroMorphisms C] {X : C} (K : S.OneCellCWStructure X) (M : S.SmashData)

/-- Characterisation (the skeleta change only at cells): if no cell has dimension in `(a, b]`,
then `X⁽ᵃ⁾ → X⁽ᵇ⁾` is an isomorphism. Fails if a cell-free step is only a stable equivalence.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem isIso_skeleton_map_of_forall_not_mem {a b : ℤ} (hab : a ≤ b)
    (h : ∀ n, a < n → n ≤ b → n ∉ K.cells) : IsIso (K.skeleton.map (homOfLE hab)) := by
  have key : ∀ d : ℕ, ∀ b (hab : a ≤ b), b = a + d → (∀ n, a < n → n ≤ b → n ∉ K.cells) →
      IsIso (K.skeleton.map (homOfLE hab)) := by
    intro d
    induction d with
    | zero =>
      intro b hab hb _
      have := homOfLE_isIso_of_eq hab (by omega)
      infer_instance
    | succ d ih =>
      intro b hab hb h
      have h₁ : a ≤ b - 1 := by omega
      have e : homOfLE hab = homOfLE h₁ ≫ homOfLE (by omega : b - 1 ≤ b) := rfl
      rw [e, Functor.map_comp]
      have := ih (b - 1) h₁ (by omega) fun n h₂ h₃ => h n h₂ (by omega)
      have := K.isIso_of_not_mem b (h b (by omega) le_rfl)
      infer_instance
  exact key (b - a).toNat b hab (by omega) h

/-- Degenerate (`I = ∅`): a CW spectrum with no cells is zero. Fails without the zero limit of
the skeleta at `-∞` (any constant tower would qualify), or without the colimit condition.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem isZero_of_cells_eq_empty (hK : K.cells = ∅) : IsZero X := by
  have hiso : ∀ {a b : ℤ} (hab : a ≤ b), IsIso (K.skeleton.map (homOfLE hab)) := fun hab =>
    isIso_skeleton_map_of_forall_not_mem K hab fun n _ _ => by simp [hK]
  have hz : ∀ n, IsZero (K.skeleton.obj n) := by
    intro n
    let c : Cone K.skeleton :=
      { pt := K.skeleton.obj n
        π :=
          { app := fun m => inv (K.skeleton.map (homOfLE (min_le_right m n))) ≫
              K.skeleton.map (homOfLE (min_le_left m n))
            naturality := fun m m' f => by
              have u : min m n ≤ min m' n := min_le_min_right n (leOfHom f)
              have e₁ : K.skeleton.map (homOfLE (min_le_right m n)) =
                  K.skeleton.map (homOfLE u) ≫ K.skeleton.map (homOfLE (min_le_right m' n)) := by
                rw [← Functor.map_comp]; rfl
              have e₂ : K.skeleton.map (homOfLE (min_le_left m n)) ≫ K.skeleton.map f =
                  K.skeleton.map (homOfLE u) ≫ K.skeleton.map (homOfLE (min_le_left m' n)) := by
                rw [← Functor.map_comp, ← Functor.map_comp]; rfl
              have e₃ : inv (K.skeleton.map (homOfLE (min_le_right m n))) =
                  inv (K.skeleton.map (homOfLE (min_le_right m' n))) ≫
                    inv (K.skeleton.map (homOfLE u)) := by
                rw [IsIso.eq_comp_inv, IsIso.inv_comp_eq, IsIso.eq_comp_inv]
                exact e₁.symm
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                Category.assoc, e₃, e₂, IsIso.inv_hom_id_assoc] } }
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← K.eq_zero_of_cone c n]
    exact (IsIso.inv_hom_id _).symm
  exact (IsZero.iff_id_eq_zero _).2 (K.isColimit.hom_ext fun j => (hz j).eq_of_src _ _)

/-- Characterisation (the `E_1`-page `⊕_{s∈I} π_t E[s]` is zero off the cell dimensions, and so
is every later page): the cohomological `E_r^{s,t}` vanishes for `s ∉ I`. Fails if the tower is
indexed off by one against the skeleta, or if cell-free steps are only stable equivalences.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem cohomology_page_subsingleton_of_not_mem (E : C) (r s t : ℤ) (hr : 1 ≤ r)
    (hs : s ∉ K.cells) : Subsingleton ((K.cohomologyTower M E).page S r s t hr) := by
  have := K.isIso_of_not_mem s hs
  refine page_subsingleton_of_isIso _ r s t hr ?_
  exact (inferInstance : IsIso ((M.func.flip.obj (S.Q.obj E)).map
    (K.skeleton.map (homOfLE (by omega : s - 1 ≤ s))).op))

/-- Characterisation (`E` enters through its Ω-spectrum replacement `QE`): if `QE ≃ 0`, every
stage `F(X⁽ⁿ⁾, QE)` of the cohomological tower is zero. Fails for the underived `F(X⁽ⁿ⁾, E)`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem isZero_cohomologyTower_obj_of_isZero {E : C} (hE : IsZero (S.Q.obj E)) (n : ℤ) :
    IsZero ((K.cohomologyTower M E).tower.obj (op n)) := by
  change IsZero ((M.func.obj (op (K.skeleton.obj n))).obj (S.Q.obj E))
  exact (IsZero.iff_id_eq_zero _).2
    (((M.adj (K.skeleton.obj n)).homEquiv _ (S.Q.obj E)).symm.injective (hE.eq_of_tgt _ _))

/-- Characterisation (the homological `E^1_{s,t} = ⊕_{s∈I} π_t E[s]` is zero off the cell
dimensions, and so is every later page): the homological `E^r_{s,t}` vanishes for `s ∉ I`. Fails
for the reindexing `s ↦ -s` (which reads the cell `s + 1`) or a negation off by one.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem homologicalPage_subsingleton_of_not_mem (E : C) (r s t : ℤ) (hr : 1 ≤ r)
    (hs : s ∉ K.cells) : Subsingleton (K.homologicalPage M E r s t hr) := by
  have := isIso_skeleton_map_of_forall_not_mem K (by omega : -(1 - s) ≤ -(1 - s - 1))
    fun n h₁ h₂ => by rwa [show n = s by omega]
  refine page_subsingleton_of_isIso _ r (1 - s) t hr ?_
  exact (inferInstance : IsIso ((M.smash.obj E).map
    (K.skeleton.map (homOfLE (by omega : -(1 - s) ≤ -(1 - s - 1))))))

/-- Characterisation (the homological `d_r : E^r_{s,t} → E^r_{s-r,t+r-1}` is the differential of
the homological tower at `(1 - s, t)`): moved back along `1 - (s - r) = 1 - s + r`,
`homologicalDifferential` is `FilteredSpectrum.differential` at `(1 - s, t)`, whose target
`(1 - s + r, t + r - 1)` is `E^r_{s-r,t+r-1}`; `d_r` lowers `s + t` by one. Fails for a zero or
otherwise altered `d_r`, for the target `E^r_{s-r,t-r+1}` in the source, which looks to us like a misprint (no such transport),
and for a reindexing other than `s ↦ 1 - s`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem pageEquivOfEq_homologicalDifferential (E : C) (r s t : ℤ) (hr : 1 ≤ r)
    (x : K.homologicalPage M E r s t hr) :
    pageEquivOfEq (K.homologyTower M E) r (by omega : 1 - (s - r) = 1 - s + r) (t + r - 1) hr
        (K.homologicalDifferential M E r s t hr x) =
      (K.homologyTower M E).differential S r (1 - s) t hr x := by
  have key : ∀ {a b : ℤ} (h : a = b) (h' : b = a)
      (y : (K.homologyTower M E).page S r a (t + r - 1) hr),
      pageEquivOfEq (K.homologyTower M E) r h' (t + r - 1) hr
        (pageEquivOfEq (K.homologyTower M E) r h (t + r - 1) hr y) = y := by
    intro a b h h' y
    subst h
    rfl
  exact key _ _ _

/-- Characterisation (`E` enters as a smash factor): if `E ≃ 0`, every stage `E ∧ X⁽⁻ⁿ⁾` of the
homological tower is zero. Fails for a tower that forgets `E`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem isZero_homologyTower_obj_of_isZero {E : C} (hE : IsZero E) (n : ℤᵒᵖ) :
    IsZero ((K.homologyTower M E).tower.obj n) := by
  change IsZero ((M.smash.flip.obj (K.skeleton.obj (-unop n))).obj E)
  exact (IsZero.iff_id_eq_zero _).2
    (((M.adj (K.skeleton.obj (-unop n))).homEquiv E _).injective (hE.eq_of_src _ _))

/-- The arrow `F(X⁽ˢ⁾, QE) → F(X⁽ˢ⁻¹⁾, QE)` is `F(C(φ_s), QE) → F(X⁽ˢ⁻¹⁾, QE)`. -/
def cohomologyArrowIso (E : C) (s : ℤ) (hs : s ∈ K.cells) :
    Arrow.mk ((M.func.map (K.skeleton.map (homOfLE (by omega : s - 1 ≤ s))).op).app
      (S.Q.obj E)) ≅
        Arrow.mk ((M.func.map (S.coneIncl.app (Arrow.mk (K.attach s hs))).op).app (S.Q.obj E)) :=
  Arrow.isoMk ((M.func.mapIso (K.coneIso s hs).op).app (S.Q.obj E)) (Iso.refl _) (by
    simp only [Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Iso.refl_hom, Arrow.mk_hom]
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, K.coneIncl_comp_coneIso]
    exact (Category.comp_id _).symm)

/-- The canonical identification `π_{t-s} F(F(X⁽ˢ⁾, QE) → F(X⁽ˢ⁻¹⁾, QE)) ≅ π_t E` at a cell
`s ∈ I`: `X⁽ˢ⁾ ≅ C(φ_s)`, the comparison map `F(S¹ ∧ F_m Sᵏ, QE) → F(F(C(φ_s), QE) → F(X⁽ˢ⁻¹⁾, QE))`
of `SmashData` and `π_{t-s} F(S¹ ∧ F_m Sᵏ, QE) ≅ π_t E` (`k - m = s - 1`). -/
def cohomologyCellIso (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    (S.trueHomotopy (t - s)).obj ((K.cohomologyTower M E).fiber S s (s - 1)) ≅
      (S.trueHomotopy t).obj E :=
  (S.trueHomotopy (t - s)).mapIso (S.fiber.mapIso (cohomologyArrowIso K M E s hs)) ≪≫
    (@asIso _ _ _ _ _ (M.isIso_funcFiberCone E (K.attach s hs) (t - s))).symm ≪≫
      (M.funcFree (K.level s) (K.sphereDim s) (t - s)).app E ≪≫
        eqToIso (congrArg (fun k => (S.trueHomotopy k).obj E)
          (show t - s + (1 + ((K.sphereDim s : ℤ) - K.level s)) = t by
            have := K.sphereDim_sub_level s hs; omega))

/-- Test (the canonical cohomological `E_1` on a cell): `E_1^{s,t} ≅ π_t E` for `s ∈ I`, the
page identification `E_1^{s,t} = π_{t-s} F(F(X⁽ˢ⁾, QE) → F(X⁽ˢ⁻¹⁾, QE))` followed by
`cohomologyCellIso`. Its identifying equation is `cohomologyCellIso_inv_fiberProj`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def cohomologyPageOneEquiv (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    (K.cohomologyTower M E).page S 1 s t ≃+ (S.trueHomotopy t).obj E :=
  (pageOneEquiv _ s t).trans (cohomologyCellIso K M E s t hs).addCommGroupIsoToAddEquiv

/-- Characterisation (identifying equation of the cohomological `E_1 ≅ π_t E`): the class of
`y ∈ π_t E` projects in `π_{t-s} F(X⁽ˢ⁾, QE)` to the image of `y ∈ π_{t-s} F(S¹ ∧ F_m Sᵏ, QE)`
under `F(X⁽ˢ⁾ ≅ C(φ_s) → S¹ ∧ F_m Sᵏ, QE)`, the collapse onto the `s`-cell. Fails for a tower
indexed off by one, for `F(X⁽ⁿ⁾, E)` in place of `F(X⁽ⁿ⁾, QE)`, for a comparison map not lying over
the cone projection, or for a shift of the wrong sign in `funcFree`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem cohomologyCellIso_inv_fiberProj (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    (cohomologyCellIso K M E s t hs).inv ≫ (S.trueHomotopy (t - s)).map
      (S.fiberProj.app ((K.cohomologyTower M E).tower.mapArrow.obj
        (FilteredSpectrum.idx s (s - 1)))) =
      eqToHom (congrArg (fun k => (S.trueHomotopy k).obj E)
          (show t = t - s + (1 + ((K.sphereDim s : ℤ) - K.level s)) by
            have := K.sphereDim_sub_level s hs; omega)) ≫
        (M.funcFree (K.level s) (K.sphereDim s) (t - s)).inv.app E ≫
          (S.trueHomotopy (t - s)).map ((M.func.map (S.coneProj.app
            (Arrow.mk (K.attach s hs))).op).app (S.Q.obj E) ≫
              (M.func.map (K.coneIso s hs).inv.op).app (S.Q.obj E)) := by
  have key : M.funcFiberCone E (K.attach s hs) ≫
      S.fiber.map (cohomologyArrowIso K M E s hs).inv ≫ S.fiberProj.app (Arrow.mk
        ((M.func.map (K.skeleton.map (homOfLE (by omega : s - 1 ≤ s))).op).app (S.Q.obj E))) =
      (M.func.map (S.coneProj.app (Arrow.mk (K.attach s hs))).op).app (S.Q.obj E) ≫
        (M.func.map (K.coneIso s hs).inv.op).app (S.Q.obj E) := by
    rw [S.fiberProj.naturality, reassoc_of% (M.funcFiberCone_fiberProj E (K.attach s hs))]
    rfl
  have key' := congrArg (S.trueHomotopy (t - s)).map key
  simp only [Functor.map_comp] at key'
  simp only [cohomologyCellIso, Iso.trans_inv, Iso.symm_inv, asIso_hom, eqToIso.inv, Iso.app_inv,
    Category.assoc]
  exact whisker_eq _ (whisker_eq _ key')

/-- Characterisation (cohomological `E_1` on a cell): `E_1^{s,t} ≅ π_t E` for `s ∈ I`
(`cohomologyPageOneEquiv`). Fails for a tower indexed off by one against the skeleta, for a
smash or function spectrum not tied to `S`, or for a cell of the wrong dimension.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem nonempty_cohomology_page_one_equiv (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    Nonempty ((K.cohomologyTower M E).page S 1 s t ≃+ (S.trueHomotopy t).obj E) :=
  ⟨cohomologyPageOneEquiv K M E s t hs⟩

/-- The arrow `E ∧ X⁽ˢ⁻¹⁾ → E ∧ X⁽ˢ⁾` of the homological tower is
`E ∧ X⁽ˢ⁻¹⁾ → E ∧ C(φ_s)`. -/
def homologyArrowIso (E : C) (s : ℤ) (hs : s ∈ K.cells) :
    Arrow.mk ((M.smash.obj E).map (K.skeleton.map
        (homOfLE (by omega : -(1 - s) ≤ -(1 - s - 1))))) ≅
      Arrow.mk ((M.smash.obj E).map (S.coneIncl.app (Arrow.mk (K.attach s hs)))) :=
  Arrow.isoMk ((M.smash.obj E).mapIso (K.skeleton.mapIso (eqToIso (by omega))))
    ((M.smash.obj E).mapIso (K.skeleton.mapIso (eqToIso (by omega)) ≪≫ (K.coneIso s hs).symm))
    (by
      have h : K.skeleton.map (eqToHom (by omega : -(1 - s) = s - 1)) ≫
          S.coneIncl.app (Arrow.mk (K.attach s hs)) =
            K.skeleton.map (homOfLE (by omega : -(1 - s) ≤ -(1 - s - 1))) ≫
              K.skeleton.map (eqToHom (by omega : -(1 - s - 1) = s)) ≫ (K.coneIso s hs).inv := by
        have h' := (Iso.eq_comp_inv _).2 (K.coneIncl_comp_coneIso s hs)
        refine (congrArg (fun g => K.skeleton.map (eqToHom (by omega : -(1 - s) = s - 1)) ≫ g)
          h').trans ?_
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (K.coneIso s hs).inv) ?_).trans (Category.assoc _ _ _))
        exact (K.skeleton.map_comp _ _).symm.trans (K.skeleton.map_comp
          (homOfLE (by omega : -(1 - s) ≤ -(1 - s - 1))) (eqToHom (by omega : -(1 - s - 1) = s)))
      show (M.smash.obj E).map _ ≫ (M.smash.obj E).map _ =
        (M.smash.obj E).map _ ≫ (M.smash.obj E).map (_ ≫ _)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (M.smash.obj E).map h)

/-- The canonical identification `π_{s+t-1} F(E ∧ X⁽ˢ⁻¹⁾ → E ∧ X⁽ˢ⁾) ≅ π_t E` at a cell `s ∈ I`:
`X⁽ˢ⁾ ≅ C(φ_s)`, the comparison map `E ∧ F_m Sᵏ → F(E ∧ X⁽ˢ⁻¹⁾ → E ∧ C(φ_s))` of `SmashData` and
`π_{s+t-1}(E ∧ F_m Sᵏ) ≅ π_t E` (`k - m = s - 1`). -/
def homologyCellIso (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    (S.trueHomotopy (t - (1 - s))).obj ((K.homologyTower M E).fiber S (1 - s) (1 - s - 1)) ≅
      (S.trueHomotopy t).obj E :=
  (S.trueHomotopy (t - (1 - s))).mapIso (S.fiber.mapIso (homologyArrowIso K M E s hs)) ≪≫
    (@asIso _ _ _ _ _ (M.isIso_smashFiberCone E (K.attach s hs) (t - (1 - s)))).symm ≪≫
      (M.smashFree (K.level s) (K.sphereDim s) (t - (1 - s))).app E ≪≫
        eqToIso (congrArg (fun k => (S.trueHomotopy k).obj E)
          (show t - (1 - s) - ((K.sphereDim s : ℤ) - K.level s) = t by
            have := K.sphereDim_sub_level s hs; omega))

/-- Test (the canonical homological `E^1` on a cell): `E^1_{s,t} ≅ π_t E` for `s ∈ I`, the page
identification `E^1_{s,t} = π_{s+t-1} F(E ∧ X⁽ˢ⁻¹⁾ → E ∧ X⁽ˢ⁾)` followed by `homologyCellIso`. Its
identifying equation is `homologyCellIso_inv_fiberProj`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def homologicalPageOneEquiv (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    K.homologicalPage M E 1 s t ≃+ (S.trueHomotopy t).obj E :=
  (pageOneEquiv _ (1 - s) t).trans (homologyCellIso K M E s t hs).addCommGroupIsoToAddEquiv

/-- Characterisation (identifying equation of the homological `E^1 ≅ π_t E`): the class of
`y ∈ π_t E` projects in `π_{s+t-1}(E ∧ X⁽ˢ⁻¹⁾)` to `π_{s+t-1}(E ∧ φ_s)` of
`y ∈ π_{s+t-1}(E ∧ F_m Sᵏ)`: the cell class is carried by the attaching map. Fails for a reindexing
other than `s ↦ 1 - s`, for a tower forgetting `E`, or for a comparison map not lying over `E ∧ f`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem homologyCellIso_inv_fiberProj (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    (homologyCellIso K M E s t hs).inv ≫ (S.trueHomotopy (t - (1 - s))).map
      (S.fiberProj.app ((K.homologyTower M E).tower.mapArrow.obj
        (FilteredSpectrum.idx (1 - s) (1 - s - 1)))) =
      eqToHom (congrArg (fun k => (S.trueHomotopy k).obj E)
          (show t = t - (1 - s) - ((K.sphereDim s : ℤ) - K.level s) by
            have := K.sphereDim_sub_level s hs; omega)) ≫
        (M.smashFree (K.level s) (K.sphereDim s) (t - (1 - s))).inv.app E ≫
          (S.trueHomotopy (t - (1 - s))).map ((M.smash.obj E).map (K.attach s hs) ≫
            (M.smash.obj E).map (K.skeleton.map (eqToHom (by omega : s - 1 = -(1 - s))))) := by
  have key : M.smashFiberCone E (K.attach s hs) ≫
      S.fiber.map (homologyArrowIso K M E s hs).inv ≫ S.fiberProj.app (Arrow.mk
        ((M.smash.obj E).map (K.skeleton.map (homOfLE (by omega : -(1 - s) ≤ -(1 - s - 1)))))) =
      (M.smash.obj E).map (K.attach s hs) ≫
        (M.smash.obj E).map (K.skeleton.map (eqToHom (by omega : s - 1 = -(1 - s)))) := by
    rw [S.fiberProj.naturality, reassoc_of% (M.smashFiberCone_fiberProj E (K.attach s hs))]
    rfl
  have key' := congrArg (S.trueHomotopy (t - (1 - s))).map key
  simp only [Functor.map_comp] at key'
  simp only [homologyCellIso, Iso.trans_inv, Iso.symm_inv, asIso_hom, eqToIso.inv, Iso.app_inv,
    Category.assoc, Functor.map_comp]
  exact whisker_eq _ (whisker_eq _ (key'.trans (Functor.map_comp _ _ _)))

/-- Characterisation (homological `E^1` on a cell): `E^1_{s,t} ≅ π_t E` for `s ∈ I`
(`homologicalPageOneEquiv`). Fails for a reindexing other than `s ↦ 1 - s`, for a tower
forgetting `E`, or for a smash product not tied to `S`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem nonempty_homologicalPage_one_equiv (E : C) (s t : ℤ) (hs : s ∈ K.cells) :
    Nonempty (K.homologicalPage M E 1 s t ≃+ (S.trueHomotopy t).obj E) :=
  ⟨homologicalPageOneEquiv K M E s t hs⟩

/-- The `d_r` of the homological tower commutes with `pageEquivOfEq`. -/
theorem differential_pageEquivOfEq (E : C) (r : ℤ) (hr : 1 ≤ r) {a b : ℤ} (h : a = b) (u : ℤ)
    (z : (K.homologyTower M E).page S r a u hr) :
    (K.homologyTower M E).differential S r b u hr (pageEquivOfEq (K.homologyTower M E) r h u hr z) =
      pageEquivOfEq (K.homologyTower M E) r (by omega : a + r = b + r) (u + r - 1) hr
        ((K.homologyTower M E).differential S r a u hr z) := by
  subst h
  rfl

/-- Characterisation (`d_r ∘ d_r = 0`): `d_r : E^r_{s-r,t+r-1} → E^r_{s-2r,t+2r-2}` after
`d_r : E^r_{s,t} → E^r_{s-r,t+r-1}` is zero, when the smash products `E ∧ X⁽ⁿ⁾` are Ω-spectra
(every spectrum in a setting whose true and naive groups agree, e.g. `KU_ℚ`-modules). Fails for a
`d_r` that is not induced by the connecting maps of the homological tower (e.g. a shifted or
mis-indexed differential).
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem homologicalDifferential_homologicalDifferential (E : C)
    (hΩ : ∀ n, S.IsOmegaSpectrum ((M.smash.obj E).obj (K.skeleton.obj n)))
    (r s t : ℤ) (hr : 1 ≤ r) (x : K.homologicalPage M E r s t hr) :
    K.homologicalDifferential M E r (s - r) (t + r - 1) hr
      (K.homologicalDifferential M E r s t hr x) = 0 := by
  simp only [homologicalDifferential, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  rw [differential_pageEquivOfEq K M, differential_differential _ (fun n => hΩ _), map_zero,
    map_zero]

/-- Test (the reindexing of the skeletal filtration into a tower is `n ↦ -n`): `negIndex`
sends `3` to `-3`. Fails for a negation off by one (`n ↦ -n - 1`), which makes the homological
`E^1_{s,t}` read the cell `s + 1`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem negIndex_obj_three : negIndex.obj (op (3 : ℤ)) = -3 := rfl

omit [HasZeroMorphisms C] in
/-- Characterisation (the transport `E_r^{a,t} ≃+ E_r^{b,t}` along `a = b` is the identity):
along `rfl` it fixes every class. Fails for a transport that is a non-identity automorphism of
the page (e.g. the sign `x ↦ -x`), which would flip the sign of the homological `d_r`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem pageEquivOfEq_rfl (T : FilteredSpectrum C) (r a t : ℤ) (hr : 1 ≤ r)
    (x : T.page S r a t hr) : pageEquivOfEq (S := S) T r (rfl : a = a) t hr x = x := rfl

/-- Characterisation (the homological `d_r` is induced by the connecting map): on the class of
`y ∈ π_{s+t-1}` of the fibre of `E ∧ X⁽ˢ⁻¹⁾ → E ∧ X⁽ˢ⁺ʳ⁻¹⁾`, `d_r [y]` is the class of its lift
`δ̃ y` in `E^r_{s-r,t+r-1}`. Fails for the zero map, for a `d_r` read off a page other than
`(1 - s, t)`, or for a transport that is not the identity.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem homologicalDifferential_toPage (E : C) (r s t : ℤ) (hr : 1 ≤ r)
    (y : (S.trueHomotopy (t - (1 - s))).obj
      ((K.homologyTower M E).fiber S (1 - s + r - 1) (1 - s - 1))) :
    K.homologicalDifferential M E r s t hr ((K.homologyTower M E).toPage S r (1 - s) t hr y) =
      pageEquivOfEq (K.homologyTower M E) r (by omega : 1 - s + r = 1 - (s - r)) (t + r - 1) hr
        ((K.homologyTower M E).toPage S r (1 - s + r) (t + r - 1) hr
          ((K.homologyTower M E).boundaryLift S r (1 - s) t hr y)) :=
  congrArg (pageEquivOfEq (K.homologyTower M E) r (by omega) (t + r - 1) hr)
    (differential_toPage _ r (1 - s) t hr y)

end SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

namespace SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity.MoorePrep

/-- ℤ-graded abelian groups. -/
abbrev Gr : Type 1 := Discrete ℤ ⥤ AddCommGrpCat.{0}

/-- `k ↦ 1 + k` on `Discrete ℤ`, inverse `k ↦ k - 1`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ :=
  Discrete.equivalence ⟨fun k => 1 + k, fun k => k - 1, fun k => by simp, fun k => by simp⟩

/-- The shift equivalence of `Gr`: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : Gr ≌ Gr := succEquiv.congrLeft

/-- A graded group sends parallel morphisms of degrees to the same map. -/
theorem map_eq_map (X : Gr) {a b : Discrete ℤ} (g g' : a ⟶ b) : X.map g = X.map g' :=
  congrArg X.map (Subsingleton.elim _ _)

/-- `ker a × coker b`. -/
def kc {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (a.hom.ker × (D ⧸ b.hom.range))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((p.hom.comp a.hom.ker.subtype).codRestrict a'.hom.ker fun x => by
      change a' (p x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply, x.2, map_zero])
    (QuotientAddGroup.map _ _ s.hom fun _ ⟨x, hx⟩ =>
      ⟨r x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply]⟩))

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => kc (f.hom.app ⟨k⟩) (f.hom.app ⟨1 + k⟩)

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow Gr ⥤ Gr where
  obj := fib
  map φ := Discrete.natTrans fun k => kcMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨1 + k.as⟩) (φ.right.app ⟨1 + k.as⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `coker a × ker b`. -/
def ck {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of ((B ⧸ a.hom.range) × b.hom.ker)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    (QuotientAddGroup.map _ _ q.hom fun _ ⟨x, hx⟩ =>
      ⟨p x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply]⟩)
    ((r.hom.comp b.hom.ker.subtype).codRestrict b'.hom.ker fun x => by
      change b' (r x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply, x.2, map_zero]))

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => ck (f.hom.app ⟨k⟩) (f.hom.app ⟨k - 1⟩)

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow Gr ⥤ Gr where
  obj := cone
  map φ := Discrete.natTrans fun k => ckMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨k.as - 1⟩) (φ.right.app ⟨k.as - 1⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `S¹ ∧ −`: `(S¹ ∧ X)_k = X_{k-1}`. -/
abbrev susp : Gr ⥤ Gr := shiftEquiv.functor

/-- `Ω`: `(ΩX)_k = X_{1+k}`. -/
abbrev loop : Gr ⥤ Gr := shiftEquiv.inverse

/-- `π_k X = X_k`. -/
abbrev naive (k : ℤ) : Gr ⥤ AddCommGrpCat.{0} := (evaluation _ _).obj ⟨k⟩

/-- The morphism `a ⟶ b` of `Discrete ℤ` for `a = b`. -/
def dh {a b : Discrete ℤ} (h : a.as = b.as) : a ⟶ b := eqToHom (Discrete.ext h)

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  AddCommGrpCat.ofHom (a.hom.ker.subtype.comp (AddMonoidHom.fst _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inl _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  AddCommGrpCat.ofHom (b.hom.ker.subtype.comp (AddMonoidHom.snd _ _))

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fibFunctor where
  app f := Discrete.natTrans fun k => kcIncl (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : fibFunctor ⟶ Arrow.leftFunc where
  app f := Discrete.natTrans fun k => kcProj (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ coneFunctor where
  app f := Discrete.natTrans fun k => ckIncl (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp where
  app f := Discrete.natTrans fun k => ckProj (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- Transport of kernels along a morphism of degrees. -/
def kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) :
    (f.app a).hom.ker →+ (f.app b).hom.ker :=
  ((X.map g).hom.comp (f.app a).hom.ker.subtype).codRestrict _ fun x => by
    change f.app b (X.map g x.1) = 0
    rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, x.2, map_zero]

/-- Transporting a kernel element there and back is the identity. -/
theorem kerTr_kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) (g' : b ⟶ a)
    (x : (f.app a).hom.ker) : kerTr f g' (kerTr f g x) = x := by
  refine Subtype.ext ?_
  change X.map g' (X.map g x.1) = x.1
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, map_eq_map X _ (𝟙 _), X.map_id]
  rfl

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow Gr) (k : Discrete ℤ) :
    kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) ⟶
      ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((-AddMonoidHom.id _).comp (AddMonoidHom.snd _ _))
    ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.fst _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow Gr) (k : Discrete ℤ) :
    ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) ⟶
      kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.snd _ _))
    ((-AddMonoidHom.id _).comp (AddMonoidHom.fst _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop where
  app f := Discrete.natTrans fun k => fiberToLoopConeApp f k
  naturality f g φ := by
    ext k ⟨x, c⟩
    induction c using QuotientAddGroup.induction_on
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change QuotientAddGroup.mk (-_) = QuotientAddGroup.mk (φ.right.app _ (-_))
      rw [map_neg]
    · exact (NatTrans.naturality_apply φ.left _ x.1).symm

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The part of `ℤ` in degree `j` of `F_m Sⁿ`: all of `ℤ` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : AddSubgroup ℤ where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The free spectrum `F_m Sⁿ`: `ℤ` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : Gr := Discrete.functor fun j => AddCommGrpCat.of (freeSub m n j)

/-- The generator of `(F_m Sⁿ)_{n-m} = ℤ`. -/
def freeGen (m n : ℕ) : freeSub m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : Gr) (x : X.obj ⟨(n : ℤ) - m⟩) : free m n ⟶ X :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    { toFun := fun g => if h : j.as = (n : ℤ) - m then (g : ℤ) • X.map (dh h.symm) x else 0
      map_zero' := by split_ifs <;> simp
      map_add' := fun g g' => by split_ifs <;> simp [add_smul] }

/-- The graded model of the homotopy setting: `π_k X = X_k`, stable equivalences the
isomorphisms. -/
def gradedSetting : HomotopySetting.{0} Gr where
  naive := naive
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f.app k) := fun k => h k.as
    exact (NatIso.isIso_of_isIso_app f : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((naive k).map f))
  susp := susp
  loop := loop
  adj := shiftEquiv.toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (susp.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (loop.map f))
  stableEquivalence_unit X := (inferInstance : IsIso (shiftEquiv.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k :=
    { app := fun X => X.map (dh (show k = 1 + k - 1 by omega))
      naturality := fun _ _ f => (f.naturality _).symm }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    simp [shiftEquiv]
    exact map_eq_map X _ _
  free := free
  freeClass m n X f := f.app ⟨(n : ℤ) - m⟩ (freeGen m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ x := ⟨freeMap m n X x, by
    change (if h : (n : ℤ) - m = (n : ℤ) - m then ((1 : ℤ)) • X.map (dh h.symm) x else 0) = x
    rw [dif_pos rfl, one_smul, dh, eqToHom_refl, X.map_id]
    rfl⟩
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
        exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneFunctor
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _
        (fun x => Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f).app k) := fun k =>
      ⟨fiberToLoopConeInv f k, by
        ext ⟨x, c⟩
        exact Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c), by
        ext ⟨c, x⟩
        exact Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x)⟩
    exact (NatIso.isIso_of_isIso_app (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (f.left.map (dh (show k = 1 + k - 1 by omega))) x.1.1 =
      (shiftEquiv.unit.app f.left).app ⟨k⟩ x.1.1
    simp [shiftEquiv]
    rw [map_eq_map f.left (succEquiv.unit.app _) (dh (show k = 1 + k - 1 by omega))]
    rfl

/-- Degree `j` of the skeleton `𝕊⁽ⁿ⁾`: all of `ℤ` if `n ≥ 0` and `j = 0`, else `0`. -/
def skelSub (n j : ℤ) : AddSubgroup ℤ where
  carrier := {z | n < 0 ∨ j ≠ 0 → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- `skelSub` grows with `n`. -/
theorem skelSub_mono {n n' : ℤ} (h : n ≤ n') (j : ℤ) : skelSub n j ≤ skelSub n' j :=
  fun _ hz h' => hz (h'.imp (fun h'' => by omega) id)

/-- The relations of `(𝕊/2)⁽ⁿ⁾`: `2ℤ` for `n ≥ 1`, `0` otherwise. -/
def mooreRel (n : ℤ) : AddSubgroup ℤ where
  carrier := {z | 2 ∣ z ∧ (n < 1 → z = 0)}
  zero_mem' := ⟨dvd_zero 2, fun _ => rfl⟩
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  neg_mem' ha := ⟨(dvd_neg).2 ha.1, fun h => by rw [ha.2 h, neg_zero]⟩

/-- The relations grow with `n`. -/
theorem mooreRel_mono {n n' : ℤ} (h : n ≤ n') : mooreRel n ≤ mooreRel n' :=
  fun _ hz => ⟨hz.1, fun h' => hz.2 (by omega)⟩

/-- The skeleton `(𝕊/2)⁽ⁿ⁾`: `0` for `n < 0`, `ℤ` in degree `0` for `n = 0`, `ℤ/2` in degree `0`
for `n ≥ 1`. -/
def mooreObj (n : ℤ) : Gr :=
  Discrete.functor fun j =>
    AddCommGrpCat.of (skelSub n j ⧸ (mooreRel n).addSubgroupOf (skelSub n j))

/-- The map `(𝕊/2)⁽ⁿ⁾ → (𝕊/2)⁽ⁿ'⁾` induced by the identity of `ℤ`. -/
def mooreMap {n n' : ℤ} (hA : ∀ j, skelSub n j ≤ skelSub n' j) (hR : mooreRel n ≤ mooreRel n') :
    mooreObj n ⟶ mooreObj n' :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    (QuotientAddGroup.map _ _ (AddSubgroup.inclusion (hA j.as)) fun _ hx => hR hx)

/-- The skeleta of `𝕊/2`. -/
def mooreSkeleton : ℤ ⥤ Gr where
  obj := mooreObj
  map f := mooreMap (skelSub_mono (leOfHom f)) (mooreRel_mono (leOfHom f))
  map_id _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl

/-- `(𝕊/2)⁽ⁿ⁾ = 0` for `n < 0`. -/
theorem isZero_mooreObj {n : ℤ} (hn : n < 0) : IsZero (mooreObj n) :=
  Functor.isZero _ fun j => @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => by
    induction a using QuotientAddGroup.induction_on with | H a =>
    induction b using QuotientAddGroup.induction_on with | H b =>
    rw [Subtype.ext ((a.2 (Or.inl hn)).trans (b.2 (Or.inl hn)).symm)]⟩

/-- Degree `j` of `(𝕊/2)⁽ⁿ⁾` lies in that of `(𝕊/2)⁽¹⁾`. -/
theorem skelSub_le_one (n j : ℤ) : skelSub n j ≤ skelSub 1 j :=
  fun _ hz h => hz (h.imp (fun h => by omega) id)

/-- The relations of `(𝕊/2)⁽ⁿ⁾` lie in those of `(𝕊/2)⁽¹⁾`. -/
theorem mooreRel_le_one (n : ℤ) : mooreRel n ≤ mooreRel 1 :=
  fun _ hz => ⟨hz.1, fun h => by omega⟩

/-- The Moore spectrum `𝕊/2`: `ℤ/2` in degree `0`. -/
abbrev moore : Gr := mooreObj 1

/-- The inclusions `(𝕊/2)⁽ⁿ⁾ → 𝕊/2`. -/
def mooreι : mooreSkeleton ⟶ (Functor.const ℤ).obj moore where
  app n := mooreMap (skelSub_le_one n) (mooreRel_le_one n)
  naturality _ _ _ := by
    ext j x
    induction x using QuotientAddGroup.induction_on
    rfl

/-- For `n ≥ 1`, `(𝕊/2)⁽ⁿ⁾ → 𝕊/2 → (𝕊/2)⁽ⁿ⁾` is the identity. -/
theorem mooreι_comp_map {n : ℤ} (hn : 1 ≤ n) :
    mooreι.app n ≫ mooreSkeleton.map (homOfLE hn) = 𝟙 _ := by
  ext j x
  induction x using QuotientAddGroup.induction_on
  rfl

/-- `𝕊/2` is the union of its skeleta. -/
def mooreIsColimit : IsColimit (Cocone.mk moore mooreι) where
  desc s := s.ι.app 1
  fac s n := by
    by_cases hn : n ≤ 1
    · exact s.w (homOfLE hn)
    · have hw := s.w (homOfLE (by omega : (1 : ℤ) ≤ n))
      dsimp only at hw ⊢
      rw [← hw]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.ι.app n)
        (mooreι_comp_map (by omega : (1 : ℤ) ≤ n))).trans (Category.id_comp _))
  uniq s m hm := by
    have e : mooreι.app 1 = 𝟙 _ := by
      ext j x
      induction x using QuotientAddGroup.induction_on
      rfl
    rw [← hm 1]
    dsimp only
    rw [e]
    exact (Category.id_comp m).symm

/-- The level of the free spectrum carrying the attaching map of the `n`-cell: `F_0 S⁰` for the
`1`-cell, `F_1 S⁰` otherwise. -/
def mooreLevel (n : ℤ) : ℕ := if n = 1 then 0 else 1

/-- The class attaching the `n`-cell: `2 ∈ π_0 (𝕊/2)⁽⁰⁾ = ℤ` for `n = 1`, `0` otherwise. -/
def mooreAttachClass (n : ℤ) : (mooreObj (n - 1)).obj ⟨((0 : ℕ) : ℤ) - (mooreLevel n : ℤ)⟩ :=
  QuotientAddGroup.mk ⟨if n = 1 then 2 else 0, fun h => by
    split_ifs with h1
    · subst h1
      simp [mooreLevel] at h
    · rfl⟩

/-- The attaching map `φₙ : F_m S⁰ → (𝕊/2)⁽ⁿ⁻¹⁾` of the `n`-cell (`φ₁ = 2`). -/
abbrev mooreAttach (n : ℤ) : gradedSetting.free (mooreLevel n) 0 ⟶ mooreObj (n - 1) :=
  freeMap (mooreLevel n) 0 (mooreObj (n - 1)) (mooreAttachClass n)

/-- The components of `φₙ`. -/
theorem mooreAttach_app_apply (n : ℤ) (j : Discrete ℤ) (g : freeSub (mooreLevel n) 0 j.as) :
    (mooreAttach n).app j g = if h : j.as = ((0 : ℕ) : ℤ) - (mooreLevel n : ℤ) then
      (g : ℤ) • (mooreObj (n - 1)).map (dh h.symm) (mooreAttachClass n) else 0 := rfl

/-- The skeletal inclusion `(𝕊/2)⁽ⁿ⁻¹⁾ → (𝕊/2)⁽ⁿ⁾`. -/
abbrev mooreStep (n : ℤ) : mooreObj (n - 1) ⟶ mooreObj n :=
  mooreMap (skelSub_mono (by omega : n - 1 ≤ n)) (mooreRel_mono (by omega : n - 1 ≤ n))

/-- The attaching class dies in `(𝕊/2)⁽ⁿ⁾` (`2 = 0` in `ℤ/2`). -/
theorem mooreStep_attachClass (n : ℤ) : (mooreStep n).app _ (mooreAttachClass n) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (by
    change (if n = 1 then (2 : ℤ) else 0) ∈ mooreRel n
    split_ifs with h1
    · exact ⟨dvd_refl 2, fun h2 => by omega⟩
    · exact zero_mem _)

/-- `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾` kills `φₙ`. -/
theorem mooreAttach_comp (n : ℤ) : mooreAttach n ≫ mooreStep n = 0 := by
  ext j g
  change (mooreStep n).app j ((mooreAttach n).app j g) = 0
  erw [mooreAttach_app_apply]
  split_ifs with h
  · rw [map_zsmul]
    refine smul_eq_zero_of_right _ ?_
    erw [NatTrans.naturality_apply]
    exact (congrArg _ (mooreStep_attachClass n)).trans (map_zero _)
  · exact map_zero _

/-- `φ₁ = 2` in degree `0`. -/
theorem mooreAttach_one_apply (j : ℤ) (hj : j = 0) (g : freeSub (mooreLevel 1) 0 j) :
    (mooreAttach 1).app ⟨j⟩ g =
      QuotientAddGroup.mk ⟨2 * (g : ℤ), fun h => absurd h (by simp [hj])⟩ := by
  subst hj
  erw [mooreAttach_app_apply]
  rw [dif_pos (by simp [mooreLevel])]
  change (g : ℤ) • (QuotientAddGroup.mk _ : skelSub (1 - 1) 0 ⧸ _) = _
  exact (QuotientAddGroup.mk_zsmul _ _ _).symm.trans
    (congrArg QuotientAddGroup.mk (Subtype.ext (by
      show (g : ℤ) • (if (1 : ℤ) = 1 then (2 : ℤ) else 0) = 2 * g; simp [mul_comm])))

/-- The elements of `(𝕊/2)⁽ᵐ⁾`, `m < 0`, are zero. -/
theorem mooreObj_eq_zero {m : ℤ} (hm : m < 0) (j : Discrete ℤ) (a : (mooreObj m).obj j) :
    a = 0 := by
  induction a using QuotientAddGroup.induction_on with | H a =>
  exact congrArg QuotientAddGroup.mk (Subtype.ext (a.2 (Or.inl hm)))

/-- The `ker φₙ` summand of `C(φₙ)_k → (𝕊/2)⁽ⁿ⁾_k`: the identity of `F_1 S⁰` for the
`0`-cell, `0` for the `1`-cell (where `ker(2) = 0`). -/
def moorePart (n k : ℤ) :
    ((mooreAttach n).app ⟨k - 1⟩).hom.ker →+ (mooreObj n).obj ⟨k⟩ where
  toFun x := QuotientAddGroup.mk ⟨if n = 0 then
    ((show freeSub (mooreLevel n) 0 (k - 1) from x.1) : ℤ) else 0, fun h => by
      split_ifs with h0
      · subst h0
        have hx : k - 1 ≠ ((0 : ℕ) : ℤ) - ((mooreLevel 0 : ℕ) : ℤ) →
            ((show freeSub (mooreLevel 0) 0 (k - 1) from x.1) : ℤ) = 0 := x.1.2
        exact hx (by simp [mooreLevel] at h ⊢; omega)
      · rfl⟩
  map_zero' := by split_ifs <;> rfl
  map_add' x y := by split_ifs <;> [rfl; exact (add_zero _).symm]

/-- The identification `C(φₙ) → (𝕊/2)⁽ⁿ⁾`: `([y], x) ↦ [y] + x`. -/
def mooreConeHom (n : ℤ) : gradedSetting.cone.obj (Arrow.mk (mooreAttach n)) ⟶ mooreObj n :=
  Discrete.natTrans fun k => AddCommGrpCat.ofHom
    ((QuotientAddGroup.lift _ ((mooreStep n).app ⟨k.as⟩).hom (by
        rintro _ ⟨g, rfl⟩
        exact AddMonoidHom.mem_ker.2
          (congrArg (fun φ => (φ.app (⟨k.as⟩ : Discrete ℤ)).hom g) (mooreAttach_comp n)))).comp
      (AddMonoidHom.fst _ _) + (moorePart n k.as).comp (AddMonoidHom.snd _ _))

/-- `C(φₙ) → (𝕊/2)⁽ⁿ⁾` on elements. -/
theorem mooreConeHom_apply (n k : ℤ) (y : (mooreObj (n - 1)).obj ⟨k⟩)
    (x : ((mooreAttach n).app ⟨k - 1⟩).hom.ker) :
    (mooreConeHom n).app ⟨k⟩ (QuotientAddGroup.mk y, x) =
      (mooreStep n).app ⟨k⟩ y + moorePart n k x := rfl

/-- `X⁽ⁿ⁻¹⁾ → C(φₙ) → (𝕊/2)⁽ⁿ⁾` is the skeletal inclusion. -/
theorem coneIncl_comp_mooreConeHom (n : ℤ) :
    gradedSetting.coneIncl.app (Arrow.mk (mooreAttach n)) ≫ mooreConeHom n = mooreStep n := by
  ext k y
  exact (mooreConeHom_apply n k.as y 0).trans ((congrArg _ (map_zero _)).trans (add_zero _))

/-- `C(φ₀) ≅ (𝕊/2)⁽⁰⁾ = 𝕊` degreewise. -/
theorem bijective_mooreConeHom_zero (k : ℤ) :
    Function.Bijective ((mooreConeHom 0).app ⟨k⟩).hom := by
  have hc : ∀ c : (mooreObj (0 - 1)).obj ⟨k⟩ ⧸ ((mooreAttach 0).app ⟨k⟩).hom.range, c = 0 := by
    intro c
    induction c using QuotientAddGroup.induction_on with | H c =>
    rw [mooreObj_eq_zero (by norm_num) _ c]
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, x⟩ h => ?_, fun y => ?_⟩
  · obtain rfl := hc c
    rw [← QuotientAddGroup.mk_zero] at h
    erw [mooreConeHom_apply, map_zero, zero_add] at h
    have h' := (QuotientAddGroup.eq_zero_iff _).1 h
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    exact h'.2 (by norm_num)
  · induction y using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨z, hz⟩ := y
    have hz' : z ∈ freeSub (mooreLevel 0) 0 (k - 1) := fun h => hz (Or.inr (by
      simp [mooreLevel] at h; omega))
    refine ⟨(0, ⟨⟨z, hz'⟩, mooreObj_eq_zero (by norm_num) _ _⟩), ?_⟩
    rw [← QuotientAddGroup.mk_zero]
    erw [mooreConeHom_apply, map_zero, zero_add]
    rfl

/-- `C(φ₁) ≅ (𝕊/2)⁽¹⁾ = 𝕊/2` degreewise (`coker 2 = ℤ/2`, `ker 2 = 0`). -/
theorem bijective_mooreConeHom_one (k : ℤ) :
    Function.Bijective ((mooreConeHom 1).app ⟨k⟩).hom := by
  have hp : ∀ x, moorePart 1 k x = 0 := fun x => rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, x⟩ h => ?_, fun y => ?_⟩
  · induction c using QuotientAddGroup.induction_on with | H c =>
    erw [mooreConeHom_apply, hp, add_zero] at h
    induction c using QuotientAddGroup.induction_on with | H c =>
    obtain ⟨z, hz⟩ := c
    have h' := (QuotientAddGroup.eq_zero_iff _).1 h
    obtain ⟨w, rfl⟩ := h'.1
    refine Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ?_) ?_
    · by_cases hk : k = 0
      · subst hk
        exact ⟨⟨w, fun h => absurd (by simp [mooreLevel]) h⟩, mooreAttach_one_apply 0 rfl _⟩
      · rw [show (⟨2 * w, hz⟩ : skelSub (1 - 1) k) = 0 from Subtype.ext (hz (Or.inr hk))]
        exact zero_mem _
    · obtain ⟨⟨v, hv⟩, hx⟩ := x
      refine Subtype.ext (Subtype.ext ?_)
      by_cases hk : k - 1 = 0
      · have hx' : (mooreAttach 1).app ⟨k - 1⟩ ⟨v, hv⟩ = 0 := hx
        rw [mooreAttach_one_apply (k - 1) hk ⟨v, hv⟩] at hx'
        have h2 : 2 * v = 0 := ((QuotientAddGroup.eq_zero_iff _).1 hx').2 (by norm_num)
        change v = 0
        omega
      · exact hv (by simp [mooreLevel]; omega)
  · induction y using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨z, hz⟩ := y
    refine ⟨(QuotientAddGroup.mk (QuotientAddGroup.mk ⟨z, fun h => hz (h.imp (by omega) id)⟩),
      0), ?_⟩
    erw [mooreConeHom_apply, map_zero, add_zero]
    rfl

/-- `C(φₙ) → (𝕊/2)⁽ⁿ⁾` is an isomorphism for the two cells. -/
theorem isIso_mooreConeHom (n : ℤ) (hn : n = 0 ∨ n = 1) : IsIso (mooreConeHom n) := by
  have : ∀ k, IsIso ((mooreConeHom n).app k) := fun ⟨k⟩ =>
    (ConcreteCategory.isIso_iff_bijective _).2 (by
      rcases hn with rfl | rfl
      · exact bijective_mooreConeHom_zero k
      · exact bijective_mooreConeHom_one k)
  exact NatIso.isIso_of_isIso_app _

end SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity.MoorePrep

namespace SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

open MoorePrep

/-- Example: the mod-`2` Moore spectrum `𝕊/2` (`ℤ/2` in degree `0`) of the graded setting, with
cells in dimensions `0` and `1`. The skeleta are `0` below `0`, `𝕊` at `0` and `𝕊/2` from `1` on;
the `0`-cell is attached along `0 : F_1 S⁰ → 0` and the `1`-cell along `φ₁ = 2 : F_0 S⁰ → 𝕊`,
with `C(φ₁) ≅ 𝕊/2`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (a CW spectrum with one cell in each dimension of `I`).
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def mooreTwoCells_prepWitness : gradedSetting.OneCellCWStructure moore where
  cells := {0, 1}
  skeleton := mooreSkeleton
  ι := mooreι
  isColimit := mooreIsColimit
  eq_zero_of_cone c n := by
    have hz := isZero_mooreObj (lt_of_le_of_lt (min_le_right n (-1)) (by norm_num : (-1 : ℤ) < 0))
    rw [← c.w (homOfLE (min_le_left n (-1)))]
    exact (congrArg (· ≫ _) (hz.eq_of_tgt (c.π.app _) 0)).trans zero_comp
  level := mooreLevel
  sphereDim _ := 0
  sphereDim_sub_level n h := by
    rcases h with rfl | rfl <;> simp [mooreLevel]
  attach n _ := mooreAttach n
  coneIso n h := @asIso _ _ _ _ (mooreConeHom n) (isIso_mooreConeHom n h)
  coneIncl_comp_coneIso n _ := coneIncl_comp_mooreConeHom n
  isIso_of_not_mem n h := by
    have h0 : n ≠ 0 := fun e => h (Or.inl e)
    have h1 : n ≠ 1 := fun e => h (Or.inr e)
    by_cases hneg : n < 0
    · exact ⟨(isZero_mooreObj hneg).to_ _, (isZero_mooreObj (by omega)).eq_of_src _ _,
        (isZero_mooreObj hneg).eq_of_src _ _⟩
    · refine ⟨mooreMap (fun _ _ hz h' => hz (h'.imp (fun h'' => absurd h'' (by omega)) id))
        (fun _ hz => ⟨hz.1, fun h' => absurd h' (by omega)⟩), ?_, ?_⟩ <;>
      · ext j x
        induction x using QuotientAddGroup.induction_on
        rfl

/-- Non-degeneracy of `mooreTwoCells_prepWitness`: the attaching map `φ₁ = 2 : F_0 S⁰ → 𝕊` of its
`1`-cell is not zero. Fails for the one-cell sphere, whose only attaching map is `0`.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
theorem mooreTwoCells_prepWitness_attach_one_ne_zero :
    mooreTwoCells_prepWitness.attach 1 (by simp [mooreTwoCells_prepWitness]) ≠ 0 := by
  intro h
  let g : freeSub (mooreLevel 1) 0 0 := ⟨1, fun h' => absurd (by simp [mooreLevel]) h'⟩
  have e : (mooreAttach 1).app ⟨0⟩ g = 0 :=
    congrArg (fun φ : gradedSetting.free (mooreLevel 1) 0 ⟶ mooreObj (1 - 1) => φ.app ⟨0⟩ g) h
  rw [mooreAttach_one_apply 0 rfl] at e
  have h2 : 2 * (1 : ℤ) = 0 := ((QuotientAddGroup.eq_zero_iff _).1 e).2 (by norm_num)
  omega

end SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

namespace SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity.PeriodicPrep

open TensorProduct

/-- ℚ-vector spaces. -/
abbrev Vq : Type 1 := ModuleCat.{0} ℚ

/-- ℤ/2-graded ℚ-vector spaces `(X₀, X₁)`. -/
abbrev Pq : Type 1 := Vq × Vq

/-- The underlying abelian group. -/
abbrev fgt : Vq ⥤ AddCommGrpCat.{0} := forget₂ Vq AddCommGrpCat.{0}

/-- Zero morphisms of `Pq`, componentwise. -/
scoped instance instHasZeroMorphismsPqPrep : HasZeroMorphisms Pq where
  zero X Y := ⟨((0 : X.1 ⟶ Y.1), (0 : X.2 ⟶ Y.2))⟩
  comp_zero _ _ := Prod.hom_ext comp_zero comp_zero
  zero_comp _ _ _ _ := Prod.hom_ext zero_comp zero_comp

/-- The part of parity `b` (`false` even, `true` odd). -/
def par : Bool → (Pq ⥤ Vq)
  | false => CategoryTheory.Prod.fst Vq Vq
  | true => CategoryTheory.Prod.snd Vq Vq

/-- `S¹ ∧ −` and `Ω`: swap the parts. -/
abbrev swapP : Pq ⥤ Pq := CategoryTheory.Prod.swap Vq Vq

theorem bodd_one_add (k : ℤ) : Int.bodd (1 + k) = !Int.bodd k := by
  simp [Int.bodd_add]

theorem bodd_sub' (j x : ℤ) : Int.bodd (j - x) = xor (Int.bodd j) (Int.bodd x) := by
  rw [sub_eq_add_neg, Int.bodd_add, Int.bodd_neg]

theorem sqA {A B A' B' : Vq} {a : A ⟶ B} {a' : A' ⟶ B'} {p : A ⟶ A'} {q : B ⟶ B'}
    (h : a ≫ q = p ≫ a') (x : A) : q.hom (a.hom x) = a'.hom (p.hom x) :=
  congrArg (fun g => g.hom x) h

/-- `ker a × coker b`. -/
def kcV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : Vq :=
  ModuleCat.of ℚ (LinearMap.ker a.hom × (D ⧸ LinearMap.range b.hom))

/-- `ker a × coker b` on compatible squares. -/
def kcMapV {A B C D A' B' C' D' : Vq} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kcV a b ⟶ kcV a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((p.hom.comp (LinearMap.ker a.hom).subtype).codRestrict (LinearMap.ker a'.hom) fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← sqA hp,
        LinearMap.mem_ker.1 x.2, map_zero])
    ((LinearMap.range b.hom).mapQ (LinearMap.range b'.hom) s.hom fun _ ⟨x, hx⟩ =>
      ⟨r.hom x, by rw [← sqA hr, hx]⟩))

/-- `coker a × ker b`. -/
def ckV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : Vq :=
  ModuleCat.of ℚ ((B ⧸ LinearMap.range a.hom) × LinearMap.ker b.hom)

/-- `coker a × ker b` on compatible squares. -/
def ckMapV {A B C D A' B' C' D' : Vq} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ckV a b ⟶ ckV a' b' :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((LinearMap.range a.hom).mapQ (LinearMap.range a'.hom) q.hom fun _ ⟨x, hx⟩ =>
      ⟨p.hom x, by rw [← sqA hp, hx]⟩)
    ((r.hom.comp (LinearMap.ker b.hom).subtype).codRestrict (LinearMap.ker b'.hom) fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← sqA hr,
        LinearMap.mem_ker.1 x.2, map_zero]))

theorem sq1 {f g : Arrow Pq} (φ : f ⟶ g) : f.hom.1 ≫ φ.right.1 = φ.left.1 ≫ g.hom.1 :=
  congrArg Prod.fst (Arrow.w φ).symm

theorem sq2 {f g : Arrow Pq} (φ : f ⟶ g) : f.hom.2 ≫ φ.right.2 = φ.left.2 ≫ g.hom.2 :=
  congrArg Prod.snd (Arrow.w φ).symm

/-- The homotopy fibre `F(f)_i = ker f_i × coker f_{i+1}`. -/
def fibP : Arrow Pq ⥤ Pq where
  obj f := (kcV f.hom.1 f.hom.2, kcV f.hom.2 f.hom.1)
  map φ := (kcMapV _ _ _ _ (sq1 φ) (sq2 φ), kcMapV _ _ _ _ (sq2 φ) (sq1 φ))
  map_id _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨_, y⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl
  map_comp _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨_, y⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl

/-- The mapping cone `C(f)_i = coker f_i × ker f_{i+1}`. -/
def coneP : Arrow Pq ⥤ Pq where
  obj f := (ckV f.hom.1 f.hom.2, ckV f.hom.2 f.hom.1)
  map φ := (ckMapV _ _ _ _ (sq1 φ) (sq2 φ), ckMapV _ _ _ _ (sq2 φ) (sq1 φ))
  map_id _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨y, _⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl
  map_comp _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨y, _⟩ <;>
      induction y using Submodule.Quotient.induction_on <;> rfl

/-- `D → coker b → ker a × coker b`. -/
def kcInclV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kcV a b :=
  ModuleCat.ofHom (LinearMap.inr ℚ _ _ ∘ₗ (LinearMap.range b.hom).mkQ)

/-- `ker a × coker b → A`. -/
def kcProjV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : kcV a b ⟶ A :=
  ModuleCat.ofHom ((LinearMap.ker a.hom).subtype ∘ₗ LinearMap.fst ℚ _ _)

/-- `B → coker a → coker a × ker b`. -/
def ckInclV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ckV a b :=
  ModuleCat.ofHom (LinearMap.inl ℚ _ _ ∘ₗ (LinearMap.range a.hom).mkQ)

/-- `coker a × ker b → C`. -/
def ckProjV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : ckV a b ⟶ C :=
  ModuleCat.ofHom ((LinearMap.ker b.hom).subtype ∘ₗ LinearMap.snd ℚ _ _)

/-- `F(f) → Ω C(f)`, `(x, c) ↦ (-c, x)`. -/
def fltcV {A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) : kcV a b ≅ ckV b a :=
  LinearEquiv.toModuleIso ((LinearEquiv.prodComm ℚ _ _).trans
    (LinearEquiv.prodCongr (LinearEquiv.neg ℚ) (LinearEquiv.refl ℚ _)))

/-- The inclusion `ΩY → F(f)`. -/
def fiberInclP : Arrow.rightFunc ⋙ swapP ⟶ fibP where
  app f := (kcInclV f.hom.1 f.hom.2, kcInclV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;>
      exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `F(f) → X`. -/
def fiberProjP : fibP ⟶ Arrow.leftFunc where
  app f := (kcProjV f.hom.1 f.hom.2, kcProjV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;> rfl

/-- The inclusion `Y → C(f)`. -/
def coneInclP : Arrow.rightFunc ⟶ coneP where
  app f := (ckInclV f.hom.1 f.hom.2, ckInclV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;>
      exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`. -/
def coneProjP : coneP ⟶ Arrow.leftFunc ⋙ swapP where
  app f := (ckProjV f.hom.1 f.hom.2, ckProjV f.hom.2 f.hom.1)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext y <;> rfl

/-- The comparison `F(f) → Ω C(f)`. -/
def fltcP : fibP ⟶ coneP ⋙ swapP where
  app f := ((fltcV f.hom.1 f.hom.2).hom, (fltcV f.hom.2 f.hom.1).hom)
  naturality _ _ _ := by
    refine Prod.hom_ext ?_ ?_ <;> ext ⟨x, c⟩ <;>
      induction c using Submodule.Quotient.induction_on <;>
      exact Prod.ext (by
        change -(Submodule.Quotient.mk _) = Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_neg]
        exact congrArg _ (map_neg _ _).symm) rfl

/-- The naive suspension map, parity by parity. -/
def suspAux : (b c : Bool) → c = !b → (par b ⋙ fgt ⟶ swapP ⋙ par c ⋙ fgt)
  | false, true, _ => 𝟙 _
  | true, false, _ => 𝟙 _
  | false, false, h => absurd h (by simp)
  | true, true, h => absurd h (by simp)

/-- The naive loop isomorphism, parity by parity. -/
def loopAux : (b c : Bool) → c = !b → (swapP ⋙ par b ⋙ fgt ≅ par c ⋙ fgt)
  | false, true, _ => Iso.refl _
  | true, false, _ => Iso.refl _
  | false, false, h => absurd h (by simp)
  | true, true, h => absurd h (by simp)

/-- The adjoint of `F_m Sⁿ → X`, parity by parity. -/
def cell : Bool → Pq
  | false => (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ PUnit)
  | true => (ModuleCat.of ℚ PUnit, ModuleCat.of ℚ ℚ)

/-- The class of a map `cell b ⟶ X`: the image of `1`. -/
def clsAux : (b : Bool) → (X : Pq) → (cell b ⟶ X) → (par b ⋙ fgt).obj X
  | false, _, f => f.1.hom (1 : ℚ)
  | true, _, f => f.2.hom (1 : ℚ)

theorem clsAux_comp (b : Bool) {X Y : Pq} (f : cell b ⟶ X) (g : X ⟶ Y) :
    clsAux b Y (f ≫ g) = (par b ⋙ fgt).map g (clsAux b X f) := by
  cases b <;> rfl

theorem clsAux_surj (b : Bool) (X : Pq) : Function.Surjective (clsAux b X) := by
  intro x
  cases b
  · exact ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x), 0), one_smul ℚ (show X.1 from x)⟩
  · exact ⟨(0, ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)), one_smul ℚ (show X.2 from x)⟩

theorem exactFibV {A₀ B₀ A₁ B₁ : Vq} (a₀ : A₀ ⟶ B₀) (a₁ : A₁ ⟶ B₁) :
    (ComposableArrows.mk₄ (fgt.map (kcProjV a₁ a₀)) (fgt.map a₁)
      (𝟙 _ ≫ fgt.map (kcInclV a₀ a₁)) (fgt.map (kcProjV a₀ a₁))).Exact := by
  rw [Category.id_comp]
  refine MoorePrep.exact_mk₄ _ _ _ _ ?_ ?_ ?_
  · exact MoorePrep.exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
  · exact MoorePrep.exact_mk₂ _ _
      (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
      (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))
  · exact MoorePrep.exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
      exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

theorem exactConeV {A₀ B₀ A₁ B₁ : Vq} (a₀ : A₀ ⟶ B₀) (a₁ : A₁ ⟶ B₁) :
    (ComposableArrows.mk₄ (fgt.map a₀) (fgt.map (ckInclV a₀ a₁))
      (fgt.map (ckProjV a₀ a₁)) (fgt.map a₁)).Exact := by
  refine MoorePrep.exact_mk₄ _ _ _ _ ?_ ?_ ?_
  · exact MoorePrep.exact_mk₂ _ _
      (fun x => Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩) rfl)
      (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hy))
  · exact MoorePrep.exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
      exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
  · exact MoorePrep.exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)

theorem exactFibAux (b c : Bool) (h : c = !b) {X Y : Pq} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((par c ⋙ fgt).map (fiberProjP.app (Arrow.mk f)))
      ((par c ⋙ fgt).map f)
      ((loopAux b c h).inv.app Y ≫ (par b ⋙ fgt).map (fiberInclP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (fiberProjP.app (Arrow.mk f)))).Exact := by
  cases b <;> cases c
  · exact absurd h (by simp)
  · exact exactFibV f.1 f.2
  · exact exactFibV f.2 f.1
  · exact absurd h (by simp)

theorem exactConeAux (b : Bool) {X Y : Pq} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((par b ⋙ fgt).map f)
      ((par b ⋙ fgt).map (coneInclP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (coneProjP.app (Arrow.mk f)))
      ((par b ⋙ fgt).map (swapP.map f))).Exact := by
  cases b
  · exact exactConeV f.1 f.2
  · exact exactConeV f.2 f.1

theorem triAux (b c : Bool) (h : c = !b) (X : Pq) :
    (suspAux b c h).app X ≫ (loopAux b c h).inv.app (swapP.obj X) =
      (par b ⋙ fgt).map ((Prod.braiding Vq Vq).toAdjunction.unit.app X) := by
  cases b <;> cases c
  · exact absurd h (by simp)
  · exact (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _).symm
  · exact (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _).symm
  · exact absurd h (by simp)

theorem signAux (b : Bool) (f : Arrow Pq) :
    (𝟭 Pq ⋙ par b ⋙ fgt).map (fiberInclP.app f ≫ fltcP.app f) =
      -(𝟭 Pq ⋙ par b ⋙ fgt).map (swapP.map (coneInclP.app f)) := by
  cases b <;> (ext y; exact Prod.ext rfl (Subtype.ext neg_zero.symm))

theorem projAux (b : Bool) (f : Arrow Pq) :
    (𝟭 Pq ⋙ par b ⋙ fgt).map (fltcP.app f ≫ swapP.map (coneProjP.app f)) =
      (𝟭 Pq ⋙ par b ⋙ fgt).map
        (fiberProjP.app f ≫ (Prod.braiding Vq Vq).toAdjunction.unit.app f.left) := by
  cases b <;> (ext y; rfl)

/-- The homotopy setting of `KU_ℚ`-modules: `π_k X = X_{k mod 2}`, stable equivalences the
isomorphisms. -/
def periodicSetting : HomotopySetting.{0} Pq where
  naive k := par (Int.bodd k) ⋙ fgt
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have h0 : IsIso (fgt.map f.1) := h 0
    have h1 : IsIso (fgt.map f.2) := h 1
    have := isIso_of_reflects_iso f.1 fgt
    have := isIso_of_reflects_iso f.2 fgt
    exact ((isIso_prod_iff Vq Vq).2 ⟨inferInstance, inferInstance⟩ : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((par (Int.bodd k) ⋙ fgt).map f))
  susp := swapP
  loop := swapP
  adj := (Prod.braiding Vq Vq).toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (swapP.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (swapP.map f))
  stableEquivalence_unit X :=
    (inferInstance : IsIso ((Prod.braiding Vq Vq).toAdjunction.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k := suspAux _ _ (bodd_one_add k)
  naiveLoop k := loopAux _ _ (bodd_one_add k)
  naiveSusp_comp_naiveLoop_inv_app k X := triAux _ _ _ X
  free m n := cell (Int.bodd ((n : ℤ) - m))
  freeClass _ _ X f := clsAux _ X f
  freeClass_comp _ _ _ _ f g := clsAux_comp _ f g
  freeClass_surjective _ _ X _ := clsAux_surj _ X
  sphere := cell false
  sphereIso := Iso.refl _
  fiber := fibP
  fiberIncl := fiberInclP
  fiberProj := fiberProjP
  exact_naive_fiber k _ _ f := exactFibAux _ _ (bodd_one_add k) f
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibP.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneP
  coneIncl := coneInclP
  coneProj := coneProjP
  exact_naive_cone k _ _ f := exactConeAux _ f
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneP.map φ))
  fiberToLoopCone := fltcP
  stableEquivalence_fiberToLoopCone f :=
    ((isIso_prod_iff Vq Vq).2 ⟨(fltcV f.hom.1 f.hom.2).isIso_hom,
      (fltcV f.hom.2 f.hom.1).isIso_hom⟩ : IsIso (fltcP.app f))
  map_fiberIncl_comp_fiberToLoopCone k f := signAux _ f
  map_fiberToLoopCone_comp_loop_map_coneProj k f := projAux _ f

/-- `(E ∧ X)₀ = E₀ ⊗ X₀ × E₁ ⊗ X₁`, `(E ∧ X)₁ = E₀ ⊗ X₁ × E₁ ⊗ X₀`. -/
def smO (E X : Pq) : Pq :=
  (ModuleCat.of ℚ ((E.1 ⊗[ℚ] X.1) × (E.2 ⊗[ℚ] X.2)),
    ModuleCat.of ℚ ((E.1 ⊗[ℚ] X.2) × (E.2 ⊗[ℚ] X.1)))

/-- `φ ∧ ψ`. -/
def smM {E E' X X' : Pq} (φ : E ⟶ E') (ψ : X ⟶ X') : smO E X ⟶ smO E' X' :=
  (ModuleCat.ofHom ((TensorProduct.map φ.1.hom ψ.1.hom).prodMap
      (TensorProduct.map φ.2.hom ψ.2.hom)),
    ModuleCat.ofHom ((TensorProduct.map φ.1.hom ψ.2.hom).prodMap
      (TensorProduct.map φ.2.hom ψ.1.hom)))

/-- `φ ↦ h ∘ φ ∘ g`. -/
def homMap {M M' N N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M']
    [AddCommGroup N] [Module ℚ N] [AddCommGroup N'] [Module ℚ N'] (g : M' →ₗ[ℚ] M)
    (h : N →ₗ[ℚ] N') : (M →ₗ[ℚ] N) →ₗ[ℚ] (M' →ₗ[ℚ] N') where
  toFun φ := h ∘ₗ φ ∘ₗ g
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

section Laws

variable {A B C D A' B' C' D' A'' B'' C'' D'' Y Y' : Type} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] [AddCommGroup C']
  [Module ℚ C'] [AddCommGroup D'] [Module ℚ D'] [AddCommGroup A''] [Module ℚ A'']
  [AddCommGroup B''] [Module ℚ B''] [AddCommGroup C''] [Module ℚ C''] [AddCommGroup D'']
  [Module ℚ D''] [AddCommGroup Y] [Module ℚ Y] [AddCommGroup Y'] [Module ℚ Y']

theorem law_sm_id :
    (TensorProduct.map (LinearMap.id : A →ₗ[ℚ] A) (LinearMap.id : B →ₗ[ℚ] B)).prodMap
      (TensorProduct.map (LinearMap.id : C →ₗ[ℚ] C) (LinearMap.id : D →ₗ[ℚ] D)) =
      LinearMap.id := by
  ext <;> simp

theorem law_sm_comp (a : A →ₗ[ℚ] A') (a' : A' →ₗ[ℚ] A'') (b : B →ₗ[ℚ] B') (b' : B' →ₗ[ℚ] B'')
    (c : C →ₗ[ℚ] C') (c' : C' →ₗ[ℚ] C'') (d : D →ₗ[ℚ] D') (d' : D' →ₗ[ℚ] D'') :
    (TensorProduct.map (a' ∘ₗ a) (b' ∘ₗ b)).prodMap (TensorProduct.map (c' ∘ₗ c) (d' ∘ₗ d)) =
      ((TensorProduct.map a' b').prodMap (TensorProduct.map c' d')) ∘ₗ
        ((TensorProduct.map a b).prodMap (TensorProduct.map c d)) := by
  ext <;> simp

theorem law_fn_id :
    (homMap (LinearMap.id : A →ₗ[ℚ] A) (LinearMap.id : B →ₗ[ℚ] B)).prodMap
      (homMap (LinearMap.id : C →ₗ[ℚ] C) (LinearMap.id : D →ₗ[ℚ] D)) = LinearMap.id := by
  ext <;> simp [homMap]

theorem law_fn_comp (a : A' →ₗ[ℚ] A) (a' : A'' →ₗ[ℚ] A') (b : B →ₗ[ℚ] B') (b' : B' →ₗ[ℚ] B'')
    (c : C' →ₗ[ℚ] C) (c' : C'' →ₗ[ℚ] C') (d : D →ₗ[ℚ] D') (d' : D' →ₗ[ℚ] D'') :
    (homMap (a ∘ₗ a') (b' ∘ₗ b)).prodMap (homMap (c ∘ₗ c') (d' ∘ₗ d)) =
      ((homMap a' b').prodMap (homMap c' d')) ∘ₗ ((homMap a b).prodMap (homMap c d)) := by
  ext <;> simp [homMap]

theorem law_left1 (u : (A ⊗[ℚ] B) × (C ⊗[ℚ] D) →ₗ[ℚ] Y) (p : A →ₗ[ℚ] A') (q : C →ₗ[ℚ] C') :
    (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ
      (TensorProduct.curry (u ∘ₗ LinearMap.inl ℚ _ _)).prod p)).coprod
        (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ
          q.prod (TensorProduct.curry (u ∘ₗ LinearMap.inr ℚ _ _)))) = u := by
  ext <;> simp

theorem law_left2 (u : (A ⊗[ℚ] B) × (C ⊗[ℚ] D) →ₗ[ℚ] Y) (p : A →ₗ[ℚ] A') (q : C →ₗ[ℚ] C') :
    (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ
      p.prod (TensorProduct.curry (u ∘ₗ LinearMap.inl ℚ _ _)))).coprod
        (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ
          (TensorProduct.curry (u ∘ₗ LinearMap.inr ℚ _ _)).prod q)) = u := by
  ext <;> simp

theorem law_right1 (g : A →ₗ[ℚ] (B →ₗ[ℚ] Y) × (C →ₗ[ℚ] Y'))
    (r : D →ₗ[ℚ] Y) (r' : D' →ₗ[ℚ] Y') :
    (TensorProduct.curry ((TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g)).coprod r ∘ₗ
      LinearMap.inl ℚ _ _)).prod (TensorProduct.curry
        ((TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g)).coprod r' ∘ₗ LinearMap.inl ℚ _ _)) =
      g := by
  ext <;> simp

theorem law_right2 (g : A →ₗ[ℚ] (B →ₗ[ℚ] Y) × (C →ₗ[ℚ] Y'))
    (r : D →ₗ[ℚ] Y) (r' : D' →ₗ[ℚ] Y') :
    (TensorProduct.curry (r.coprod (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g)) ∘ₗ
      LinearMap.inr ℚ _ _)).prod (TensorProduct.curry
        (r'.coprod (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g)) ∘ₗ LinearMap.inr ℚ _ _)) =
      g := by
  ext <;> simp

theorem law_natL (a : A'' →ₗ[ℚ] B →ₗ[ℚ] Y) (b : C'' →ₗ[ℚ] D →ₗ[ℚ] Y)
    (f₁ : A' →ₗ[ℚ] A) (f₂ : C' →ₗ[ℚ] C) (g₁ : A →ₗ[ℚ] A'') (g₂ : C →ₗ[ℚ] C'') :
    (TensorProduct.lift (a ∘ₗ g₁ ∘ₗ f₁)).coprod (TensorProduct.lift (b ∘ₗ g₂ ∘ₗ f₂)) =
      ((TensorProduct.lift (a ∘ₗ g₁)).coprod (TensorProduct.lift (b ∘ₗ g₂))) ∘ₗ
        ((TensorProduct.map f₁ LinearMap.id).prodMap (TensorProduct.map f₂ LinearMap.id)) := by
  ext <;> simp

theorem law_natR (u : A ⊗[ℚ] B →ₗ[ℚ] Y) (v : A ⊗[ℚ] D →ₗ[ℚ] C) (g₁ : Y →ₗ[ℚ] Y')
    (g₂ : C →ₗ[ℚ] C') :
    (TensorProduct.curry (g₁ ∘ₗ u)).prod (TensorProduct.curry (g₂ ∘ₗ v)) =
      ((homMap LinearMap.id g₁).prodMap (homMap LinearMap.id g₂)) ∘ₗ
        (TensorProduct.curry u).prod (TensorProduct.curry v) := by
  ext <;> simp [homMap]

end Laws

/-- The smash product as a functor of both variables. -/
def smP : Pq × Pq ⥤ Pq where
  obj p := smO p.1 p.2
  map φ := smM φ.1 φ.2
  map_id _ := Prod.hom_ext (ModuleCat.hom_ext law_sm_id) (ModuleCat.hom_ext law_sm_id)
  map_comp _ _ := Prod.hom_ext (ModuleCat.hom_ext (law_sm_comp _ _ _ _ _ _ _ _))
    (ModuleCat.hom_ext (law_sm_comp _ _ _ _ _ _ _ _))

/-- The smash product `E ∧ X` over `KU_ℚ`. -/
def smashP : Pq ⥤ Pq ⥤ Pq := Functor.curry.obj smP

/-- `F(X, Y)₀ = Hom(X₀, Y₀) × Hom(X₁, Y₁)`, `F(X, Y)₁ = Hom(X₀, Y₁) × Hom(X₁, Y₀)`. -/
def fnO (X Y : Pq) : Pq :=
  (ModuleCat.of ℚ ((X.1 →ₗ[ℚ] Y.1) × (X.2 →ₗ[ℚ] Y.2)),
    ModuleCat.of ℚ ((X.1 →ₗ[ℚ] Y.2) × (X.2 →ₗ[ℚ] Y.1)))

/-- `F(g, h)`. -/
def fnM {X X' Y Y' : Pq} (g : X' ⟶ X) (h : Y ⟶ Y') : fnO X Y ⟶ fnO X' Y' :=
  (ModuleCat.ofHom ((homMap g.1.hom h.1.hom).prodMap (homMap g.2.hom h.2.hom)),
    ModuleCat.ofHom ((homMap g.1.hom h.2.hom).prodMap (homMap g.2.hom h.1.hom)))

/-- The function spectrum as a functor of both variables. -/
def fnP : Pqᵒᵖ × Pq ⥤ Pq where
  obj p := fnO p.1.unop p.2
  map φ := fnM φ.1.unop φ.2
  map_id _ := Prod.hom_ext (ModuleCat.hom_ext law_fn_id) (ModuleCat.hom_ext law_fn_id)
  map_comp _ _ := Prod.hom_ext (ModuleCat.hom_ext (law_fn_comp _ _ _ _ _ _ _ _))
    (ModuleCat.hom_ext (law_fn_comp _ _ _ _ _ _ _ _))

/-- The function spectrum `F(X, Y)` over `KU_ℚ`. -/
def funcP : Pqᵒᵖ ⥤ Pq ⥤ Pq := Functor.curry.obj fnP

/-- `Hom(E ∧ X, Y) ≃ Hom(E, F(X, Y))`. -/
def adjEquiv (X E Y : Pq) : (smO E X ⟶ Y) ≃ (E ⟶ fnO X Y) where
  toFun f :=
    (ModuleCat.ofHom ((TensorProduct.curry (f.1.hom ∘ₗ LinearMap.inl ℚ _ _)).prod
        (TensorProduct.curry (f.2.hom ∘ₗ LinearMap.inl ℚ _ _))),
      ModuleCat.ofHom ((TensorProduct.curry (f.2.hom ∘ₗ LinearMap.inr ℚ _ _)).prod
        (TensorProduct.curry (f.1.hom ∘ₗ LinearMap.inr ℚ _ _))))
  invFun g :=
    (ModuleCat.ofHom ((TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g.1.hom)).coprod
        (TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g.2.hom))),
      ModuleCat.ofHom ((TensorProduct.lift (LinearMap.snd ℚ _ _ ∘ₗ g.1.hom)).coprod
        (TensorProduct.lift (LinearMap.fst ℚ _ _ ∘ₗ g.2.hom))))
  left_inv f := Prod.hom_ext (ModuleCat.hom_ext (law_left1 _ _ _))
    (ModuleCat.hom_ext (law_left2 _ _ _))
  right_inv g := Prod.hom_ext (ModuleCat.hom_ext (law_right1 _ _ _))
    (ModuleCat.hom_ext (law_right2 _ _ _))

/-- `− ∧ X ⊣ F(X, −)`. -/
def adjP (X : Pq) : smashP.flip.obj X ⊣ funcP.obj (Opposite.op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv E Y := adjEquiv X E Y
      homEquiv_naturality_left_symm _ _ := Prod.hom_ext
        (ModuleCat.hom_ext (law_natL _ _ _ _ _ _)) (ModuleCat.hom_ext (law_natL _ _ _ _ _ _))
      homEquiv_naturality_right _ _ := Prod.hom_ext
        (ModuleCat.hom_ext (law_natR _ _ _ _)) (ModuleCat.hom_ext (law_natR _ _ _ _)) }

theorem tmul_punit_eq_zero {M : Type} [AddCommGroup M] [Module ℚ M] (x : M ⊗[ℚ] PUnit.{1}) :
    x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul m u => rw [Subsingleton.elim u 0, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem punit_tmul_eq_zero {M : Type} [AddCommGroup M] [Module ℚ M] (x : PUnit.{1} ⊗[ℚ] M) :
    x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul u m => rw [Subsingleton.elim u 0, zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- `M ⊗ ℚ × N ⊗ 0 ≃ M`. -/
def eL (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((M ⊗[ℚ] ℚ) × (N ⊗[ℚ] PUnit.{1})) ≃ₗ[ℚ] M where
  toFun p := TensorProduct.rid ℚ M p.1
  invFun m := ((TensorProduct.rid ℚ M).symm m, 0)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv p := Prod.ext ((TensorProduct.rid ℚ M).symm_apply_apply p.1)
    (tmul_punit_eq_zero p.2).symm
  right_inv m := (TensorProduct.rid ℚ M).apply_symm_apply m

/-- `M ⊗ 0 × N ⊗ ℚ ≃ N`. -/
def eR (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((M ⊗[ℚ] PUnit.{1}) × (N ⊗[ℚ] ℚ)) ≃ₗ[ℚ] N where
  toFun p := TensorProduct.rid ℚ N p.2
  invFun n := (0, (TensorProduct.rid ℚ N).symm n)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv p := Prod.ext (tmul_punit_eq_zero p.1).symm
    ((TensorProduct.rid ℚ N).symm_apply_apply p.2)
  right_inv n := (TensorProduct.rid ℚ N).apply_symm_apply n

theorem law_sphL {A B A' B' : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] (φ₁ : A →ₗ[ℚ] A')
    (φ₂ : B →ₗ[ℚ] B') :
    (eL A' B').toLinearMap ∘ₗ ((TensorProduct.map φ₁ LinearMap.id).prodMap
      (TensorProduct.map φ₂ LinearMap.id)) = φ₁ ∘ₗ (eL A B).toLinearMap := by
  ext <;> simp [eL]

theorem law_sphR {A B A' B' : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] (φ₁ : A →ₗ[ℚ] A')
    (φ₂ : B →ₗ[ℚ] B') :
    (eR A' B').toLinearMap ∘ₗ ((TensorProduct.map φ₁ LinearMap.id).prodMap
      (TensorProduct.map φ₂ LinearMap.id)) = φ₂ ∘ₗ (eR A B).toLinearMap := by
  ext <;> simp [eR]

/-- `Hom(ℚ, M) × Hom(0, N) ≃ M`. -/
def fL (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((ℚ →ₗ[ℚ] M) × (PUnit.{1} →ₗ[ℚ] N)) ≃ₗ[ℚ] M where
  toFun p := p.1 1
  invFun m := (LinearMap.toSpanSingleton ℚ M m, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext (LinearMap.ext_ring (one_smul ℚ _))
    (LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, map_zero])
  right_inv m := one_smul ℚ m

/-- `Hom(0, M) × Hom(ℚ, N) ≃ N`. -/
def fR (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    ((PUnit.{1} →ₗ[ℚ] M) × (ℚ →ₗ[ℚ] N)) ≃ₗ[ℚ] N where
  toFun p := p.2 1
  invFun n := (0, LinearMap.toSpanSingleton ℚ N n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext
    (LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, map_zero])
    (LinearMap.ext_ring (one_smul ℚ _))
  right_inv n := one_smul ℚ n

/-- An isomorphism of `Pq` from its two parts. -/
def isoP {X Y : Pq} (e₁ : X.1 ≅ Y.1) (e₂ : X.2 ≅ Y.2) : X ≅ Y where
  hom := (e₁.hom, e₂.hom)
  inv := (e₁.inv, e₂.inv)
  hom_inv_id := Prod.hom_ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := Prod.hom_ext e₁.inv_hom_id e₂.inv_hom_id

/-- `E ∧ 𝕊 ≅ E`. -/
def smashSphereP : smashP.flip.obj (cell false) ≅ 𝟭 Pq :=
  NatIso.ofComponents (fun E => isoP (eL E.1 E.2).toModuleIso (eR E.1 E.2).toModuleIso)
    (fun φ => Prod.hom_ext (ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))
      (ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom)))

section Ranks

variable {E A Y K M N M' N' : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup K] [Module ℚ K] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N']

/-- `p.prod q ≃ p × q`. -/
def prodSubEquiv (p : Submodule ℚ M) (q : Submodule ℚ N) : p.prod q ≃ₗ[ℚ] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rk_ker_prodMap (u : M →ₗ[ℚ] N) (v : M' →ₗ[ℚ] N') :
    Module.rank ℚ (LinearMap.ker (u.prodMap v)) =
      Module.rank ℚ (LinearMap.ker u) + Module.rank ℚ (LinearMap.ker v) := by
  rw [LinearMap.ker_prodMap, ← rank_prod']
  exact (prodSubEquiv _ _).rank_eq

theorem rk_coker_prodMap (u : M →ₗ[ℚ] N) (v : M' →ₗ[ℚ] N') :
    Module.rank ℚ ((N × N') ⧸ LinearMap.range (u.prodMap v)) =
      Module.rank ℚ (N ⧸ LinearMap.range u) + Module.rank ℚ (N' ⧸ LinearMap.range v) := by
  rw [← rank_prod']
  have hq : Function.Surjective ((LinearMap.range u).mkQ.prodMap (LinearMap.range v).mkQ) := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    exact ⟨(x, y), rfl⟩
  have hk : LinearMap.ker ((LinearMap.range u).mkQ.prodMap (LinearMap.range v).mkQ) =
      LinearMap.range (u.prodMap v) := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ, LinearMap.range_prodMap]
  rw [← hk]
  exact (LinearMap.quotKerEquivOfSurjective _ hq).rank_eq

theorem rk_ker_lT (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
      (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ))) =
      Module.rank ℚ E * Module.rank ℚ (LinearMap.range f) := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) _ = LinearMap.lTensor E _ from rfl,
    LinearMap.lTensor_comp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2
      (Module.Flat.lTensor_preserves_injective_linearMap _ LinearMap.inl_injective)),
    (lTensor_exact E (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)).linearMap_ker_eq,
    rank_range_of_injective _ (Module.Flat.lTensor_preserves_injective_linearMap _
      (Submodule.injective_subtype _)), rank_tensorProduct']

theorem rk_coker_lT (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ ((E ⊗[ℚ] ((Y ⧸ LinearMap.range f) × K)) ⧸ LinearMap.range
      (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
        (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ))) =
      Module.rank ℚ E * Module.rank ℚ K := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) _ = LinearMap.lTensor E _ from rfl,
    LinearMap.lTensor_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (LinearMap.lTensor_surjective E (Submodule.mkQ_surjective _))),
    (lTensor.equiv E Function.Exact.inl_snd LinearMap.snd_surjective).rank_eq,
    rank_tensorProduct']

/-- The kernel of `− ∘ c`, for `c = inl ∘ mkQ : Y → Y / range f × K`, is `Hom(K, E)`. -/
def kerHomEquiv (f : A →ₗ[ℚ] Y) :
    LinearMap.ker (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (LinearMap.id : E →ₗ[ℚ] E)) ≃ₗ[ℚ] (K →ₗ[ℚ] E) where
  toFun φ := φ.1 ∘ₗ LinearMap.inr ℚ _ _
  invFun ψ := ⟨ψ ∘ₗ LinearMap.snd ℚ _ _, by
    rw [LinearMap.mem_ker]
    ext y
    simp [homMap]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    refine Subtype.ext (LinearMap.ext ?_)
    rintro ⟨q, k⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    have h0 : φ.1 (LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y)) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) y
    change φ.1 (0, k) = φ.1 ((LinearMap.range f).mkQ y, k)
    rw [show ((LinearMap.range f).mkQ y, k) =
      LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y) + (0, k) by simp, map_add, h0, zero_add]
  right_inv ψ := by ext; simp

theorem rk_ker_homMap (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (LinearMap.id : E →ₗ[ℚ] E))) = Module.rank ℚ (K →ₗ[ℚ] E) :=
  (kerHomEquiv f).rank_eq

theorem rk_coker_homMap (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ ((Y →ₗ[ℚ] E) ⧸ LinearMap.range
      (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ) (LinearMap.id : E →ₗ[ℚ] E))) =
      Module.rank ℚ (LinearMap.range f →ₗ[ℚ] E) := by
  have hq : Function.Surjective
      (homMap (LinearMap.range f).subtype (LinearMap.id : E →ₗ[ℚ] E)) := fun ψ => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ψ
    exact ⟨g, hg⟩
  have hk : LinearMap.ker (homMap (LinearMap.range f).subtype (LinearMap.id : E →ₗ[ℚ] E)) =
      LinearMap.range (homMap (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
        (LinearMap.id : E →ₗ[ℚ] E)) := by
    ext φ
    constructor
    · intro hφ
      have hle : LinearMap.range f ≤ LinearMap.ker φ := fun y hy =>
        LinearMap.congr_fun (LinearMap.mem_ker.1 hφ) ⟨y, hy⟩
      refine ⟨LinearMap.coprod ((LinearMap.range f).liftQ φ hle) 0, ?_⟩
      ext y
      simp [homMap]
    · rintro ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨y, hy⟩
      change ψ (LinearMap.inl ℚ _ K ((LinearMap.range f).mkQ y)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero, map_zero]
  rw [← hk]
  exact (LinearMap.quotKerEquivOfSurjective _ hq).rank_eq

end Ranks

theorem law_fL {M N M' N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N'] (φ₁ : M →ₗ[ℚ] M')
    (φ₂ : N →ₗ[ℚ] N') :
    (fL M' N').toLinearMap ∘ₗ ((homMap LinearMap.id φ₁).prodMap (homMap LinearMap.id φ₂)) =
      φ₁ ∘ₗ (fL M N).toLinearMap :=
  LinearMap.ext fun _ => rfl

theorem law_fR {M N M' N' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N'] (φ₁ : M →ₗ[ℚ] M')
    (φ₂ : N →ₗ[ℚ] N') :
    (fR M' N').toLinearMap ∘ₗ ((homMap LinearMap.id φ₁).prodMap (homMap LinearMap.id φ₂)) =
      φ₂ ∘ₗ (fR M N).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- `(E ∧ F_m Sᵏ)_b ≅ E_{b + (k - m)}`, naturally in `E`. -/
def sfNat : (b c d : Bool) → d = xor b c →
    (smashP.flip.obj (cell c) ⋙ par b ⋙ fgt ≅ par d ⋙ fgt)
  | false, false, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell false) ⋙ par false) (G := par false)
      (fun E => (eL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))) fgt
  | true, false, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell false) ⋙ par true) (G := par true)
      (fun E => (eR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom))) fgt
  | false, true, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell true) ⋙ par false) (G := par true)
      (fun E => (eR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphR φ.1.hom φ.2.hom))) fgt
  | true, true, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := smashP.flip.obj (cell true) ⋙ par true) (G := par false)
      (fun E => (eL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_sphL φ.1.hom φ.2.hom))) fgt
  | false, false, true, h => absurd h (by simp)
  | true, false, false, h => absurd h (by simp)
  | false, true, false, h => absurd h (by simp)
  | true, true, true, h => absurd h (by simp)

/-- `F(S¹ ∧ F_m Sᵏ, E)_b ≅ E_{b + 1 + (k - m)}`, naturally in `E`. -/
def ffNat : (b c d : Bool) → d = xor b (!c) →
    (funcP.obj (Opposite.op (swapP.obj (cell c))) ⋙ par b ⋙ fgt ≅ par d ⋙ fgt)
  | false, false, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell false))) ⋙ par false) (G := par true)
      (fun E => (fR E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fR φ.1.hom φ.2.hom))) fgt
  | true, false, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell false))) ⋙ par true) (G := par false)
      (fun E => (fR E.2 E.1).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fR φ.2.hom φ.1.hom))) fgt
  | false, true, false, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell true))) ⋙ par false) (G := par false)
      (fun E => (fL E.1 E.2).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fL φ.1.hom φ.2.hom))) fgt
  | true, true, true, _ => Functor.isoWhiskerRight (NatIso.ofComponents
      (F := funcP.obj (Opposite.op (swapP.obj (cell true))) ⋙ par true) (G := par true)
      (fun E => (fL E.2 E.1).toModuleIso)
      (fun φ => ModuleCat.hom_ext (law_fL φ.2.hom φ.1.hom))) fgt
  | false, false, false, h => absurd h (by simp)
  | true, false, true, h => absurd h (by simp)
  | false, true, true, h => absurd h (by simp)
  | true, true, false, h => absurd h (by simp)

section Split

variable {V W₁ W₂ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W₁] [Module ℚ W₁]
  [AddCommGroup W₂] [Module ℚ W₂]

/-- A map `V → W₂` restricting to an isomorphism `ker u ≅ W₂`, zero on a chosen complement. -/
def splitMap (u : V →ₗ[ℚ] W₁) (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂) :
    V →ₗ[ℚ] W₂ :=
  (Classical.choice (nonempty_linearEquiv_of_rank_eq h)).toLinearMap ∘ₗ
    (LinearMap.ker u).projectionOnto _ (Classical.choose_spec (LinearMap.ker u).exists_isCompl)

theorem splitMap_ker (u : V →ₗ[ℚ] W₁) (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂)
    (x : LinearMap.ker u) :
    splitMap u h x.1 = Classical.choice (nonempty_linearEquiv_of_rank_eq h) x := by
  simp only [splitMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.projectionOnto_apply_left]

theorem bijective_splitMap (u : V →ₗ[ℚ] W₁) (hu : Function.Surjective u)
    (h : Module.rank ℚ (LinearMap.ker u) = Module.rank ℚ W₂) :
    Function.Bijective (u.prod (splitMap u h)) := by
  refine ⟨fun v w hvw => ?_, fun ⟨w₁, w₂⟩ => ?_⟩
  · have h1 : u v = u w := congrArg Prod.fst hvw
    have h2 : splitMap u h v = splitMap u h w := congrArg Prod.snd hvw
    let k : LinearMap.ker u := ⟨v - w, by rw [LinearMap.mem_ker, map_sub, h1, sub_self]⟩
    have hk : Classical.choice (nonempty_linearEquiv_of_rank_eq h) k = 0 := by
      rw [← splitMap_ker]
      change splitMap u h (v - w) = 0
      rw [map_sub, h2, sub_self]
    have := congrArg Subtype.val
      ((Classical.choice (nonempty_linearEquiv_of_rank_eq h)).map_eq_zero_iff.1 hk)
    exact sub_eq_zero.1 this
  · obtain ⟨v, rfl⟩ := hu w₁
    let k : LinearMap.ker u :=
      (Classical.choice (nonempty_linearEquiv_of_rank_eq h)).symm (w₂ - splitMap u h v)
    refine ⟨v + k.1, Prod.ext ?_ ?_⟩
    · change u (v + k.1) = u v
      rw [map_add, LinearMap.mem_ker.1 k.2, add_zero]
    · change splitMap u h (v + k.1) = w₂
      rw [map_add, splitMap_ker, LinearEquiv.apply_symm_apply]
      abel

end Split

/-- A map `V → ker a × coker b` over `u : V → A`, split on `ker u` by a rank count. -/
def toKc {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom)) :
    V ⟶ kcV a b :=
  let u' := u.hom.codRestrict (LinearMap.ker a.hom) fun v => LinearMap.mem_ker.2 (hu v)
  ModuleCat.ofHom (u'.prod (splitMap u' (by rw [LinearMap.ker_codRestrict]; exact h)))

theorem toKc_proj {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom)) :
    toKc a b u hu h ≫ kcProjV a b = u := by
  ext v
  rfl

theorem isIso_toKc {V A B C D : Vq} (a : A ⟶ B) (b : C ⟶ D) (u : V ⟶ A)
    (hu : ∀ v, a.hom (u.hom v) = 0)
    (h : Module.rank ℚ (LinearMap.ker u.hom) = Module.rank ℚ (D ⧸ LinearMap.range b.hom))
    (hs : ∀ x, a.hom x = 0 → ∃ v, u.hom v = x) : IsIso (toKc a b u hu h) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_splitMap _ (fun (x : LinearMap.ker a.hom) => by
    obtain ⟨v, hv⟩ := hs x.1 x.2
    exact ⟨v, Subtype.ext hv⟩) _

section Comparison

variable {E E₀ E₁ A A₀ A₁ Y Y₀ Y₁ K Q : Type} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup E₀] [Module ℚ E₀] [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A₀] [Module ℚ A₀] [AddCommGroup A₁] [Module ℚ A₁] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Y₀] [Module ℚ Y₀] [AddCommGroup Y₁] [Module ℚ Y₁] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup Q] [Module ℚ Q]

theorem sm_zero (f : A →ₗ[ℚ] Y) (x : E ⊗[ℚ] A) :
    TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ)
      (TensorProduct.map LinearMap.id f x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f a), Prod.mk_zero_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem sm_surj (f : A →ₗ[ℚ] Y) (x : E ⊗[ℚ] Y)
    (hx : TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E)
      (LinearMap.inl ℚ _ K ∘ₗ (LinearMap.range f).mkQ) x = 0) :
    ∃ v, TensorProduct.map LinearMap.id f v = x := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := E)
    (LinearMap.inl ℚ (Y ⧸ LinearMap.range f) K) LinearMap.inl_injective
  have h1 : LinearMap.lTensor E (LinearMap.inl ℚ _ K)
      (LinearMap.lTensor E (LinearMap.range f).mkQ x) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact hx
  have h2 : LinearMap.lTensor E (LinearMap.range f).mkQ x = 0 :=
    hinj (h1.trans (map_zero _).symm)
  exact ((lTensor_exact E (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)) x).1 h2

theorem rk_ker_lTf (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) f)) =
      Module.rank ℚ E * Module.rank ℚ (LinearMap.ker f) := by
  rw [show TensorProduct.map (LinearMap.id : E →ₗ[ℚ] E) f = LinearMap.lTensor E f from rfl,
    (Module.Flat.lTensor_exact E (LinearMap.exact_subtype_ker_map f)).linearMap_ker_eq,
    rank_range_of_injective _ (Module.Flat.lTensor_preserves_injective_linearMap _
      (Submodule.injective_subtype _)), rank_tensorProduct']

theorem sm_hu (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (v : (E₀ ⊗[ℚ] A₀) × (E₁ ⊗[ℚ] A₁)) :
    ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)))
      (((TensorProduct.map LinearMap.id f₀).prodMap (TensorProduct.map LinearMap.id f₁)) v) = 0 :=
  Prod.ext (sm_zero f₀ v.1) (sm_zero f₁ v.2)

theorem sm_hs (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (x : (E₀ ⊗[ℚ] Y₀) × (E₁ ⊗[ℚ] Y₁))
    (hx : ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ))) x = 0) :
    ∃ v, ((TensorProduct.map LinearMap.id f₀).prodMap
      (TensorProduct.map LinearMap.id f₁)) v = x := by
  obtain ⟨v, hv⟩ := sm_surj f₀ x.1 (congrArg Prod.fst hx)
  obtain ⟨w, hw⟩ := sm_surj f₁ x.2 (congrArg Prod.snd hx)
  exact ⟨(v, w), Prod.ext hv hw⟩

theorem rk_sm (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) :
    Module.rank ℚ (LinearMap.ker ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀) f₀).prodMap
      (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁) f₁))) =
      Module.rank ℚ (_ ⧸ LinearMap.range ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℚ] E₀)
        (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)).prodMap
        (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℚ] E₁)
          (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)))) := by
  rw [rk_ker_prodMap, rk_coker_prodMap, rk_ker_lTf, rk_ker_lTf, rk_coker_lT, rk_coker_lT]

/-- Maps vanishing on `ker f` (through `C → ker f → A`) are maps out of `A / ker f`. -/
def kerHomPEquiv (f : A →ₗ[ℚ] Y) :
    LinearMap.ker (homMap ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd ℚ Q _)
      (LinearMap.id : E →ₗ[ℚ] E)) ≃ₗ[ℚ] ((A ⧸ LinearMap.ker f) →ₗ[ℚ] E) where
  toFun φ := (LinearMap.ker f).liftQ φ.1 fun k hk => LinearMap.mem_ker.2 (by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) ((0 : Q), ⟨k, hk⟩)
    simpa [homMap] using this)
  invFun ψ := ⟨ψ ∘ₗ (LinearMap.ker f).mkQ, by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun x => ?_
    change ψ ((LinearMap.ker f).mkQ (x.2 : A)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 x.2.2, map_zero]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem rk_ker_homMapP (f : A →ₗ[ℚ] Y) :
    Module.rank ℚ (LinearMap.ker (homMap ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd ℚ Q _)
      (LinearMap.id : E →ₗ[ℚ] E))) = Module.rank ℚ (LinearMap.range f →ₗ[ℚ] E) :=
  ((kerHomPEquiv f).trans
    (f.quotKerEquivRange.arrowCongr (LinearEquiv.refl ℚ E))).rank_eq

theorem fn_zero (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) (φ : A₁ →ₗ[ℚ] E) :
    homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ) LinearMap.id
      (homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        LinearMap.id φ) = 0 := by
  ext y
  simp [homMap]

theorem fn_surj (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (ψ : ((Y₀ ⧸ LinearMap.range f₀) × LinearMap.ker f₁) →ₗ[ℚ] E)
    (hψ : homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
      LinearMap.id ψ = 0) :
    ∃ φ, homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
      (LinearMap.id : E →ₗ[ℚ] E) φ = ψ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (ψ ∘ₗ LinearMap.inr ℚ _ _)
  refine ⟨g, LinearMap.ext fun ⟨q, k⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  have h0 : ψ (LinearMap.inl ℚ _ (LinearMap.ker f₁) ((LinearMap.range f₀).mkQ y)) = 0 :=
    LinearMap.congr_fun hψ y
  change g (k : A₁) = ψ ((LinearMap.range f₀).mkQ y, k)
  rw [show ((LinearMap.range f₀).mkQ y, k) = LinearMap.inl ℚ _ (LinearMap.ker f₁)
      ((LinearMap.range f₀).mkQ y) + LinearMap.inr ℚ _ _ k by simp, map_add, h0, zero_add]
  exact LinearMap.congr_fun hg k

theorem fn_hu (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (v : (A₁ →ₗ[ℚ] E₀) × (A₀ →ₗ[ℚ] E₁)) :
    ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
      (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
        (LinearMap.id : E₁ →ₗ[ℚ] E₁)))
      (((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        LinearMap.id).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          LinearMap.id)) v) = 0 :=
  Prod.ext (fn_zero f₀ f₁ v.1) (fn_zero f₁ f₀ v.2)

theorem fn_hs (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁)
    (x : (((Y₀ ⧸ LinearMap.range f₀) × LinearMap.ker f₁) →ₗ[ℚ] E₀) ×
      (((Y₁ ⧸ LinearMap.range f₁) × LinearMap.ker f₀) →ₗ[ℚ] E₁))
    (hx : ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
      (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
        (LinearMap.id : E₁ →ₗ[ℚ] E₁))) x = 0) :
    ∃ v, ((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁))) v = x := by
  obtain ⟨v, hv⟩ := fn_surj f₀ f₁ x.1 (congrArg Prod.fst hx)
  obtain ⟨w, hw⟩ := fn_surj f₁ f₀ x.2 (congrArg Prod.snd hx)
  exact ⟨(v, w), Prod.ext hv hw⟩

theorem rk_fn (f₀ : A₀ →ₗ[ℚ] Y₀) (f₁ : A₁ →ₗ[ℚ] Y₁) :
    Module.rank ℚ (LinearMap.ker
      ((homMap ((LinearMap.ker f₁).subtype ∘ₗ LinearMap.snd ℚ (Y₀ ⧸ LinearMap.range f₀) _)
        (LinearMap.id : E₀ →ₗ[ℚ] E₀)).prodMap
        (homMap ((LinearMap.ker f₀).subtype ∘ₗ LinearMap.snd ℚ (Y₁ ⧸ LinearMap.range f₁) _)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁)))) =
      Module.rank ℚ (_ ⧸ LinearMap.range
        ((homMap (LinearMap.inl ℚ _ (LinearMap.ker f₁) ∘ₗ (LinearMap.range f₀).mkQ)
          (LinearMap.id : E₁ →ₗ[ℚ] E₁)).prodMap
        (homMap (LinearMap.inl ℚ _ (LinearMap.ker f₀) ∘ₗ (LinearMap.range f₁).mkQ)
          (LinearMap.id : E₀ →ₗ[ℚ] E₀)))) := by
  rw [rk_ker_prodMap, rk_coker_prodMap, rk_ker_homMapP, rk_ker_homMapP, rk_coker_homMap,
    rk_coker_homMap, add_comm]

end Comparison

/-- The comparison `E ∧ A → F(E ∧ Y → E ∧ C(f))`, over `E ∧ f`. -/
def sfc (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    (smashP.obj E).obj A ⟶
      fibP.obj (Arrow.mk ((smashP.obj E).map (coneInclP.app (Arrow.mk f)))) :=
  (toKc ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).1
      ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).2 ((smashP.obj E).map f).1
      (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom),
    toKc ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).2
      ((smashP.obj E).map (coneInclP.app (Arrow.mk f))).1 ((smashP.obj E).map f).2
      (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom))

theorem sfc_proj (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    sfc E f ≫ fiberProjP.app _ = (smashP.obj E).map f :=
  Prod.hom_ext (toKc_proj _ _ _ (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom))
    (toKc_proj _ _ _ (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom))

theorem isIso_sfc (E : Pq) {A Y : Pq} (f : A ⟶ Y) : IsIso (sfc E f) :=
  (isIso_prod_iff Vq Vq).2
    ⟨isIso_toKc _ _ _ (sm_hu f.1.hom f.2.hom) (rk_sm f.1.hom f.2.hom) (sm_hs f.1.hom f.2.hom),
      isIso_toKc _ _ _ (sm_hu f.2.hom f.1.hom) (rk_sm f.2.hom f.1.hom) (sm_hs f.2.hom f.1.hom)⟩

/-- The comparison `F(S¹ ∧ A, E) → F(F(C(f), E) → F(Y, E))`, over `F(C(f) → S¹ ∧ A, E)`. -/
def ffc (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    (funcP.obj (Opposite.op (swapP.obj A))).obj E ⟶
      fibP.obj (Arrow.mk ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E)) :=
  (toKc ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).1
      ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).2
      ((funcP.map (coneProjP.app (Arrow.mk f)).op).app E).1
      (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom),
    toKc ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).2
      ((funcP.map (coneInclP.app (Arrow.mk f)).op).app E).1
      ((funcP.map (coneProjP.app (Arrow.mk f)).op).app E).2
      (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))

theorem ffc_proj (E : Pq) {A Y : Pq} (f : A ⟶ Y) :
    ffc E f ≫ fiberProjP.app _ = (funcP.map (coneProjP.app (Arrow.mk f)).op).app E :=
  Prod.hom_ext (toKc_proj _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))
    (toKc_proj _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom))

theorem isIso_ffc (E : Pq) {A Y : Pq} (f : A ⟶ Y) : IsIso (ffc E f) :=
  (isIso_prod_iff Vq Vq).2
    ⟨isIso_toKc _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom) (fn_hs f.1.hom f.2.hom),
      isIso_toKc _ _ _ (fn_hu f.1.hom f.2.hom) (rk_fn f.1.hom f.2.hom) (fn_hs f.1.hom f.2.hom)⟩

end SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity.PeriodicPrep

namespace SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

open PeriodicPrep

/-- Model: `KU_ℚ`-module spectra, i.e. ℤ/2-graded ℚ-vector spaces, with the smash product over
`KU_ℚ` (graded tensor product) and function spectra (graded linear maps): `− ∧ X ⊣ F(X, −)`,
`E ∧ KU_ℚ ≅ E`, smashing with / mapping out of `Σ^{k-m} KU_ℚ` shifts parity by `k - m` naturally
in `E`, and the comparison maps of a cofibre sequence `A → Y → C(f)` (over `E ∧ f` and
`F(C(f) → S¹ ∧ A, E)`) are isomorphisms (cofibre sequences split over a field).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (`E`-homology `π_*(E ∧ X)`, `E`-cohomology through function
spectra).
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def periodicSmashData_prepWitness : periodicSetting.SmashData where
  smash := smashP
  func := funcP
  adj X := adjP X
  smashSphere := smashSphereP
  smashFree _ _ j := sfNat _ _ _ (bodd_sub' j _)
  funcFree _ _ j := ffNat _ _ _ (by rw [Int.bodd_add, bodd_one_add])
  smashFiberCone E _ _ f := sfc E f
  smashFiberCone_fiberProj E _ _ f := sfc_proj E f
  isIso_smashFiberCone := fun E {_ _} f j =>
    ((periodicSetting.trueHomotopy j).mapIso (@asIso _ _ _ _ (sfc E f) (isIso_sfc E f))).isIso_hom
  funcFiberCone E _ _ f := ffc E f
  funcFiberCone_fiberProj E _ _ f := ffc_proj E f
  isIso_funcFiberCone := fun E {_ _} f j =>
    ((periodicSetting.trueHomotopy j).mapIso (@asIso _ _ _ _ (ffc E f) (isIso_ffc E f))).isIso_hom

end SymmetricSpectrum.HomotopySetting.OneCellCWStructure.Sanity

