import Canon.AlgebraicTopology.Quasicategory.Shape.Transfer
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Topology.Instances.RatLemmas

universe u v

open CategoryTheory Limits TopologicalSpace Opposite Simplicial
open Topology (WithUpperSet)
open Topology.WithUpperSet (toUpperSet ofUpperSet)

namespace TransferSanity

/-- In `(V, S)`, every vertex `{v}` of a simplex `σ ∈ S` is itself a simplex. -/
theorem singleton_mem_of_mem {V : Type u} (K : PreAbstractSimplicialComplex V) {σ : Finset V}
    (hσ : σ ∈ K.faces) {v : V} (hv : v ∈ σ) : {v} ∈ K.faces :=
  (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- Non-instance: no complex `(Fin 2, S)` has `S = {{0, 1}}`, since the vertex `{0}` of
the simplex `{0, 1}` would have to lie in `S`. -/
theorem not_exists_faces_eq_edge :
    ¬ ∃ K : PreAbstractSimplicialComplex (Fin 2), K.faces = {{0, 1}} := by
  rintro ⟨K, hK⟩
  have h : ({0} : Finset (Fin 2)) ∈ K.faces :=
    singleton_mem_of_mem K (hK ▸ Set.mem_singleton _) (Finset.mem_insert_self 0 {1})
  rw [hK, Set.mem_singleton_iff] at h
  exact absurd h (by decide)

/-- The complex on `ℕ` whose simplices are all nonempty finite subsets. -/
def fullComplex : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := by intro s hs; exact ⟨hs, fun _ _ ht => ht⟩

/-- The zero-dimensional complex on `ℕ`: its simplices are the singletons. -/
def discreteComplex : PreAbstractSimplicialComplex ℕ where
  faces := {s | ∃ v, s = {v}}
  isRelLowerSet_faces := by
    rintro s ⟨v, rfl⟩
    refine ⟨Finset.singleton_nonempty v, fun t ht hne => ⟨v, ?_⟩⟩
    rcases Finset.subset_singleton_iff.1 ht with h | h
    · exact absurd h hne.ne_empty
    · exact h

/-- A complex on a finite vertex set is locally finite. -/
theorem isLocallyFinite_of_finite {V : Type u} [Finite V] (K : PreAbstractSimplicialComplex V) :
    K.IsLocallyFinite :=
  fun _ _ => by have := Fintype.ofFinite V; exact Set.toFinite _

/-- All nonempty finite subsets of `ℕ` do not form a locally finite complex (`{0}` lies
in infinitely many simplices). -/
theorem not_isLocallyFinite_fullComplex : ¬ fullComplex.IsLocallyFinite := fun h =>
  Set.infinite_of_injective_forall_mem (s := {τ | τ ∈ fullComplex.faces ∧ {0} ⊆ τ})
    (f := fun n : ℕ => Finset.range (n + 1))
    (fun a b hab => by simpa using congrArg Finset.card hab)
    (fun n => show Finset.range (n + 1) ∈ fullComplex.faces ∧ {0} ⊆ Finset.range (n + 1) from
      ⟨(⟨0, Finset.mem_range.2 n.succ_pos⟩ : (Finset.range (n + 1)).Nonempty),
        Finset.singleton_subset_iff.2 (Finset.mem_range.2 n.succ_pos)⟩)
    (h {0} (Finset.singleton_nonempty 0))

/-- The infinite discrete complex on `ℕ` is locally finite (local, not global, finiteness). -/
theorem isLocallyFinite_discreteComplex : discreteComplex.IsLocallyFinite := by
  rintro σ ⟨v, rfl⟩
  refine (Set.finite_singleton ({v} : Finset ℕ)).subset ?_
  rintro τ ⟨⟨w, rfl⟩, h⟩
  simp_all

/-- The full simplex on `Fin 2` (an edge). -/
def edge : AbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := by intro s hs; exact ⟨hs, fun _ _ ht => ht⟩
  singleton_mem v := Finset.singleton_nonempty v

/-- The vertex `{i}` of the edge, as a simplex. -/
abbrev edgeVertex (i : Fin 2) : edge.faces := ⟨{i}, Finset.singleton_nonempty i⟩

/-- The top simplex `{0, 1}` of the edge. -/
abbrev edgeTop : edge.faces := ⟨Finset.univ, Finset.univ_nonempty⟩

/-- Non-instance: the two endpoints `{0}, {1}` do not span a simplex of `sd(edge)` (no chain). -/
theorem not_mem_sd_endpoints :
    ({edgeVertex 0, edgeVertex 1} : Finset edge.faces) ∉ edge.barycentricSubdivision.faces := by
  rintro ⟨-, hc⟩
  have := hc (by simp) (by simp) (show edgeVertex 0 ≠ edgeVertex 1 by simp +decide)
  simp +decide at this

/-- The chain `{0} ⊂ {0, 1}` spans a simplex of `sd(edge)`. -/
theorem mem_sd_vertex_top :
    ({edgeVertex 0, edgeTop} : Finset edge.faces) ∈ edge.barycentricSubdivision.faces := by
  refine ⟨by simp, ?_⟩
  intro x hx y hy _
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first
      | exact Or.inl (Finset.subset_univ _)
      | exact Or.inr (Finset.subset_univ _)
      | simp

open Classical in
/-- The barycenter of `σ` lies in the stratum of `σ`: its support is all of `σ`. -/
theorem supportStratification_barycenter {V : Type u} (K : AbstractSimplicialComplex V)
    (σ : K.faces) : K.supportStratification (K.barycenter σ) = toUpperSet σ := by
  have : Nonempty σ.1 := (K.isRelLowerSet_faces σ.2).1.to_subtype
  have hne : (Fintype.card σ.1 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact congrArg toUpperSet (Subtype.ext (Finset.filter_true_of_mem fun v hv => ⟨hv, hne⟩))

/-- The one-vertex complex on `Unit`. -/
def pointComplex : AbstractSimplicialComplex Unit where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := by intro s hs; exact ⟨hs, fun _ _ ht => ht⟩
  singleton_mem v := Finset.singleton_nonempty v

/-- Degenerate case: `sd` of the one-vertex complex has exactly one simplex, its vertex `{*}`. -/
theorem sd_pointComplex_faces (c : Finset pointComplex.faces) :
    c ∈ pointComplex.barycentricSubdivision.faces ↔
      c = {⟨{()}, Finset.singleton_nonempty ()⟩} := by
  have hsub : Subsingleton pointComplex.faces := ⟨fun σ τ => Subtype.ext <|
    (Finset.eq_univ_of_card σ.1 (le_antisymm (Finset.card_le_univ _) σ.2.card_pos)).trans
      (Finset.eq_univ_of_card τ.1 (le_antisymm (Finset.card_le_univ _) τ.2.card_pos)).symm⟩
  constructor
  · rintro ⟨⟨x, hx⟩, -⟩
    rw [Subsingleton.elim x ⟨{()}, Finset.singleton_nonempty ()⟩] at hx
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim _ _⟩
  · rintro rfl
    exact pointComplex.barycentricSubdivision.singleton_mem _

open Classical in
/-- The affine map `|sd K| → |K|` sends the vertex `σ` of `sd K` to the barycenter `w_σ`. -/
theorem sdToRealization_vertex {V : Type u} (K : AbstractSimplicialComplex V) (σ : K.faces) :
    K.sdToRealization (Quot.mk _ ⟨⟨{σ}, K.barycentricSubdivision.singleton_mem σ⟩,
      stdSimplex.vertex ⟨σ, Finset.mem_singleton_self σ⟩⟩) = K.barycenter σ := by
  have : Nonempty σ.1 := (K.isRelLowerSet_faces σ.2).1.to_subtype
  refine (Quot.sound ⟨Finset.le_sup (f := Subtype.val) (Finset.mem_singleton_self σ),
    fun w => ⟨fun h => ?_, fun h => ?_⟩⟩).symm
  · simp [AbstractSimplicialComplex.affineComb, h]
    rw [Subsingleton.elim (default : ↥({σ} : Finset K.faces))
        ⟨σ, Finset.mem_singleton_self σ⟩,
      Pi.single_eq_same, one_mul]
  · simp [AbstractSimplicialComplex.affineComb, h]

/-- The midpoint `(1/2, 1/2)` of the edge `{0} ⊂ {0, 1}` of `sd(edge)`. -/
noncomputable def sdMid : stdSimplex ℝ ↥({edgeVertex 0, edgeTop} : Finset edge.faces) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_pair (by decide)]; norm_num⟩

/-- The point `(3/4, 1/4)` of the top simplex of the edge. -/
noncomputable def edgePt : stdSimplex ℝ ↥(edgeTop.1) :=
  ⟨fun v => if v.1 = 0 then 3 / 4 else 1 / 4, fun v => by dsimp only; split_ifs <;> norm_num, by
    rw [Finset.sum_coe_sort edgeTop.1 (fun v => if v = 0 then (3 / 4 : ℝ) else 1 / 4)]
    simp only [Fin.isValue, one_div, Fin.sum_univ_two, ↓reduceIte, one_ne_zero]; norm_num⟩

/-- `|sd K| → |K|` is affine off the vertices: `½ w_{0} + ½ w_{01} = (3/4, 1/4)`. -/
theorem sdToRealization_mid :
    edge.sdToRealization (Quot.mk _ ⟨⟨_, mem_sd_vertex_top⟩, sdMid⟩) =
      Quot.mk _ ⟨edgeTop, edgePt⟩ := by
  have h01 : edgeVertex 0 ≠ edgeTop := by
    simp only [edgeVertex, Fin.isValue, edgeTop, ne_eq, Subtype.ext_iff,
      Finset.singleton_ne_univ, not_false_eq_true]
  refine Quot.sound ⟨Finset.subset_univ _, fun w => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, hw⟩ := w
    simp only [edgePt, sdMid, AbstractSimplicialComplex.affineComb, Finset.univ_eq_attach]
    rw [Finset.sum_attach ({edgeVertex 0, edgeTop} : Finset edge.faces)
      (fun i => (1 / 2 : ℝ) * if w ∈ i.1 then ((i.1.card : ℝ))⁻¹ else 0),
      Finset.sum_pair h01]
    fin_cases w
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_div, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, inv_one, mul_one, Finset.mem_univ,
        Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, one_div,
        Finset.mem_singleton, mul_zero, Finset.mem_univ, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat, zero_add]
      norm_num
  · refine (h ?_).elim
    dsimp only [AbstractSimplicialComplex.chainTop]
    convert Finset.mem_of_subset (Finset.le_sup (f := Subtype.val)
      (show edgeTop ∈ ({edgeVertex 0, edgeTop} : Finset edge.faces) by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, or_true]))
      (Finset.mem_univ w.1)

/-- `φ` sends the vertex `σ` of `N(S)` to the constant singular `0`-simplex at the barycenter
`w_σ`. -/
theorem nerveToExitPath_vertex {V : Type u} (K : AbstractSimplicialComplex V)
    (a : (nerve K.faces) _⦋0⦌) (t : stdSimplex ℝ (Fin 1)) :
    (TopCat.toSSetObjEquiv (TopCat.of K.realization) _ ((K.nerveToExitPath.app _ a).1)) t =
      K.barycenter (a.obj 0) := by
  have : Nonempty (a.obj 0).1 := (K.isRelLowerSet_faces (a.obj 0).2).1.to_subtype
  have ht : t.1 0 = 1 := by
    simpa only [Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      using t.2.2
  show Quot.mk _ _ = Quot.mk _ _
  congr 2
  ext v
  simp only [Nat.reduceAdd, Fin.reduceLast, AbstractSimplicialComplex.affineComb,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, ContinuousMap.coe_mk, mul_ite,
    mul_zero, Finset.sum_singleton, SetLike.coe_mem, ↓reduceIte, stdSimplex.barycenter,
    Fintype.card_coe]
  exact (congrArg (· * _) ht).trans (one_mul _)

open Classical in
/-- `φ` is a section of `q = exitPathProj`: `N(S) → Sing^S(|Δ_(V,S)|) → N(S)` is the identity,
since the support of `Σ tᵢ w_{σᵢ}` is `σ_j` for `j` the last vertex with `t_j ≠ 0`. -/
theorem nerveToExitPath_comp_exitPathProj {V : Type u} (K : AbstractSimplicialComplex V) :
    K.nerveToExitPath ≫ AlexandrovStratified.exitPathProj (X := TopCat.of K.realization)
      K.supportStratification = 𝟙 (nerve K.faces) := by
  unfold AlexandrovStratified.exitPathProj
  rw [← Category.assoc, IsIso.comp_inv_eq, Category.id_comp]
  ext n : 1
  refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  refine congrArg toUpperSet (Subtype.ext (Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩))
  · obtain ⟨-, _, hne⟩ := Finset.mem_filter.1 hv
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun i => t.1 i * if v ∈ (a.obj i).1 then ((a.obj i).1.card : ℝ)⁻¹ else 0) hne
    have hvi : v ∈ (a.obj i).1 := by
      by_contra h
      exact hi (mul_eq_zero_of_right _ (if_neg h))
    exact a.monotone (Finset.le_max' _ i
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hi⟩)) hvi
  · change v ∈ (a.obj (stdSimplex.lastSupportVertex t)).1 at hv
    have hl := (Finset.mem_filter.1 (Finset.max'_mem _ _ :
      stdSimplex.lastSupportVertex t ∈ Finset.univ.filter fun i => t.1 i ≠ 0)).2
    have hvl : v ∈ (a.obj (Fin.last _)).1 := a.monotone (Fin.le_last _) hv
    refine Finset.mem_filter.2 ⟨hvl, hvl, (Finset.sum_pos'
      (fun i _ => mul_nonneg (t.2.1 i) (by split_ifs <;> positivity))
      ⟨stdSimplex.lastSupportVertex t, Finset.mem_univ _, mul_pos
        (lt_of_le_of_ne (t.2.1 _) (Ne.symm hl)) ?_⟩).ne'⟩
    rw [if_pos hv]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩))

/-- Every stratum of the `S`-stratification is nonempty: the map `|Δ_(V,S)| → S` is onto `S`. -/
theorem supportStratification_surjective {V : Type u} (K : AbstractSimplicialComplex V) :
    Function.Surjective K.supportStratification :=
  fun σ => ⟨K.barycenter (ofUpperSet σ), supportStratification_barycenter K _⟩

/-- `(0, X)` in `M` for the one-point space `X`. -/
def ptUniv0 : VerdierInterpolation Unit :=
  ⟨0, Set.univ, fun _ => isCompact_univ, fun h => absurd h (by decide)⟩

/-- `(2, ∅)` in `M` for the one-point space (`X - ∅` is compact). -/
def ptEmpty2 : VerdierInterpolation Unit :=
  ⟨2, ∅, fun h => absurd h (by decide), fun _ => by simp⟩

/-- `(1, ∅)` in `M` for the one-point space. -/
def ptEmpty1 : VerdierInterpolation Unit :=
  ⟨1, ∅, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The element `(2, ℝ - [0, 1])` of `M` for `X = ℝ`: a level-`2` subset that is not compact but
has compact complement `[0, 1]`, the co-compact side of the poset (`M₂ ≃ K(ℝ)ᵒᵖ`).
See more: Lurie, Higher Algebra, Notation 5.5.5.5 and Remark 5.5.5.6. -/
def realCocompactInterval : VerdierInterpolation ℝ :=
  ⟨2, (Set.Icc 0 1)ᶜ, fun h => absurd h (by decide), fun _ => by
    rw [compl_compl]; exact isCompact_Icc⟩

/-- `(0, K) ≤ (2, T)` always, even when `K ⊄ T`: here `(0, X) ≤ (2, ∅)`. -/
theorem univ0_le_empty2 : ptUniv0 ≤ ptEmpty2 := Or.inr ⟨rfl, rfl⟩

/-- Non-instance: `(0, X) ≰ (1, ∅)`, the cross relation only joins levels `0` and `2`. -/
theorem not_univ0_le_empty1 : ¬ ptUniv0 ≤ ptEmpty1 := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h (Set.mem_univ ())
  · exact absurd h (by decide)

/-- Non-instance: no element of level `2` lies below an element of level `0`. -/
theorem not_two_le_zero {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (a b : VerdierInterpolation X) (ha : a.level = 2) (hb : b.level = 0) : ¬ a ≤ b := by
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · rw [ha, hb] at h; exact absurd h (by decide)
  · rw [ha] at h; exact absurd h (by decide)

/-- Every fibre `M_i` of `φ : M → [2]` is nonempty (for `X = ℝ`). -/
theorem levelHom_surjective :
    Function.Surjective (VerdierInterpolation.levelHom (X := ℝ)) := by
  intro i
  refine ⟨⟨i, if i = 2 then Set.univ else ∅, fun h => ?_, fun h => ?_⟩, rfl⟩
  · subst h
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Set.finite_empty, Set.Finite.isCompact]
  · subst h
    simp only [Fin.isValue, ↓reduceIte, Set.compl_univ, Set.finite_empty, Set.Finite.isCompact]

/-- The fibre `M_0` of `φ` consists of compact subsets. -/
theorem isCompact_of_levelHom_eq_zero {X : Type u} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (a : VerdierInterpolation X)
    (h : VerdierInterpolation.levelHom a = 0) : IsCompact a.set :=
  a.isCompact_of_eq_zero h

/-- On a compact Hausdorff space the constant functor at a point is a K-sheaf. -/
theorem isKSheaf_const_punit (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    IsKSheaf ((Functor.const (Compacts X)ᵒᵖ).obj PUnit.{1}) where
  isTerminal_bot := ⟨Types.isTerminalPUnit⟩
  isPullback _ _ := IsPullback.of_id_fst
  isColimit K := by
    let top : {K' : Compacts X // (K : Set X) ⊆ interior K'} := ⟨⊤, by simp⟩
    refine ⟨{ desc := fun s => s.ι.app (op top)
              fac := fun s j => ?_
              uniq := fun s m hm => ?_ }⟩
    · have hj : j.unop ≤ top := (le_top : j.unop.1 ≤ ⊤)
      have h := s.ι.naturality (homOfLE hj).op
      simp only [Functor.comp_map, Functor.const_obj_map] at h
      exact (Category.id_comp _).trans h.symm
    · exact (Category.id_comp m).symm.trans (hm (op top))

/-- The presheaf of `A`-valued functions on compacts, `K ↦ (K → A)`, with restriction maps. -/
def compactsFun (X A : Type) [TopologicalSpace X] : (Compacts X)ᵒᵖ ⥤ Type where
  obj K := ↥(K.unop : Set X) → A
  map h := TypeCat.ofHom fun f x => f ⟨x.1, leOfHom h.unop x.2⟩

open Classical in
/-- On a discrete Hausdorff space, `K ↦ (K → A)` is a K-sheaf: `F(∅)` is a point, functions
glue along `K ∪ K'`, and `K` is its own neighbourhood, so condition (iii) is trivial. -/
theorem isKSheaf_compactsFun (X A : Type) [TopologicalSpace X] [DiscreteTopology X] :
    IsKSheaf (compactsFun X A) where
  isTerminal_bot := by
    have : IsEmpty ((⊥ : Compacts X) : Set X) := by
      rw [Compacts.coe_bot]; infer_instance
    have : Unique ((compactsFun X A).obj (op ⊥)) :=
      (Pi.uniqueOfIsEmpty _ : Unique (↥((⊥ : Compacts X) : Set X) → A))
    exact ⟨Types.isTerminalPUnit.ofIso (Equiv.equivPUnit _).symm.toIso⟩
  isPullback K K' := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, fun (f g : ↥((K ⊔ K' : Compacts X) : Set X) → A) ⟨h₁, h₂⟩ => ?_,
      fun (f₁ : ↥(K : Set X) → A) (f₂ : ↥(K' : Set X) → A) h => ?_⟩
    · funext ⟨x, hx⟩
      rcases (Compacts.coe_sup K K' ▸ hx : x ∈ (K : Set X) ∪ K') with hx | hx
      · exact congrFun h₁ ⟨x, hx⟩
      · exact congrFun h₂ ⟨x, hx⟩
    · refine ⟨fun x => if hx : x.1 ∈ (K : Set X) then f₁ ⟨x.1, hx⟩
        else f₂ ⟨x.1, ?_⟩, ?_, ?_⟩
      · rcases (Compacts.coe_sup K K' ▸ x.2 : x.1 ∈ (K : Set X) ∪ K') with h' | h'
        exacts [absurd h' hx, h']
      · funext ⟨x, hx⟩; exact dif_pos hx
      · funext ⟨x, hx⟩
        show (if h : x ∈ (K : Set X) then f₁ ⟨x, h⟩ else f₂ ⟨x, _⟩) = f₂ ⟨x, hx⟩
        split_ifs with hK
        · exact congrFun h ⟨x, hK, hx⟩
        · rfl
  isColimit K := by
    let K₀ : {K' : Compacts X // (K : Set X) ⊆ interior K'} :=
      ⟨K, by rw [interior_eq_iff_isOpen.2 (isOpen_discrete _)]⟩
    refine ⟨{ desc := fun s => s.ι.app (op K₀)
              fac := fun s j => ?_
              uniq := fun s m hm => ?_ }⟩
    · have hj : K₀ ≤ j.unop := (j.unop.2.trans interior_subset : K ≤ j.unop.1)
      exact s.ι.naturality (homOfLE hj).op |>.trans (Category.comp_id _)
    · refine (hm (op K₀)).symm.trans ?_ |>.symm
      have e : (Compacts.nbhdCocone (compactsFun X A) K).ι.app (op K₀) = 𝟙 _ :=
        (congrArg (fun h => (compactsFun X A).map h.op)
          (Subsingleton.elim (homOfLE le_rfl) (𝟙 K))).trans
          ((compactsFun X A).map_id _)
      exact (congrArg (· ≫ m) e).trans (Category.id_comp m)

/-- The presheaf `K ↦ (K → Bool)` on the compacts of the two-point discrete space `Bool` is a
K-sheaf, with `F(univ) = (Bool → Bool)`.
See more: Lurie, Higher Algebra, §5.5.5, p. 991. -/
theorem isKSheaf_compactsFun_bool : IsKSheaf (compactsFun Bool Bool) :=
  isKSheaf_compactsFun Bool Bool

/-- The presheaf `K ↦ (K nonempty → Bool)` on the compacts of the two-point discrete space: a
point at `∅` and `Bool` at every nonempty compact, with the restrictions the identity of `Bool`.
See more: Lurie, Higher Algebra, §5.5.5, p. 991. -/
def guardedBool : (Compacts Bool)ᵒᵖ ⥤ Type where
  obj K := (K.unop : Set Bool).Nonempty → Bool
  map {K L} f := TypeCat.ofHom fun (s : (K.unop : Set Bool).Nonempty → Bool) h =>
    s (h.mono (leOfHom f.unop))

/-- Non-instance (fails condition (ii) only): `guardedBool` is not a K-sheaf, since the sections
`true` on `{true}` and `false` on `{false}` agree on `{true} ∩ {false} = ∅` but do not glue to
one element of `Bool` on `{true, false}`. -/
theorem not_isKSheaf_guardedBool : ¬ IsKSheaf guardedBool := by
  intro h
  have hp := h.isPullback ⟨{true}, isCompact_singleton⟩ ⟨{false}, isCompact_singleton⟩
  rw [Types.isPullback_iff] at hp
  obtain ⟨x, hx1, hx2⟩ := hp.2.2
    (show guardedBool.obj (op ⟨{true}, isCompact_singleton⟩) from fun _ => true)
    (show guardedBool.obj (op ⟨{false}, isCompact_singleton⟩) from fun _ => false) (by
    funext h
    exfalso
    obtain ⟨b, hb⟩ := h
    cases b <;> simp at hb)
  have h1 := congrFun hx1 (⟨true, rfl⟩ : ({true} : Set Bool).Nonempty)
  have h2 := congrFun hx2 (⟨false, rfl⟩ : ({false} : Set Bool).Nonempty)
  exact absurd (h1.symm.trans h2) (by decide)

section Support

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasKernels C]

/-- For a sheaf on a compact space, `Γ_X(X; F) ≅ F(X)` (as `F(∅) = 0`). -/
theorem sectionsSupportedIn_top {X : TopCat.{u}} [T2Space X] [CompactSpace X]
    (F : TopCat.Sheaf C X) :
    Nonempty (TopCat.Presheaf.sectionsSupportedIn F.obj ⊤ ⊤ ≅ F.obj.obj (op ⊤)) := by
  have hbot : TopCat.Presheaf.diffCompact (⊤ : Opens X) ⊤ = ⊥ :=
    Opens.ext (by simp [TopCat.Presheaf.diffCompact])
  exact ⟨kernelIsoOfEq ((F.isTerminalOfEqEmpty hbot).hom_ext _ 0) ≪≫ kernelZeroIsoSource⟩

/-- For a sheaf on a compact space, `Γ_c(X; F) ≅ F(X)`: `X` is the largest compact subset. -/
theorem compactlySupportedSections_top {X : TopCat.{u}} [T2Space X] [CompactSpace X]
    [HasColimitsOfSize.{u, u} C] (F : TopCat.Sheaf C X) :
    Nonempty (TopCat.Presheaf.compactlySupportedSections F.obj ⊤ ≅ F.obj.obj (op ⊤)) := by
  let top : {K : Compacts X // (K : Set X) ⊆ (⊤ : Opens X)} :=
    ⟨⊤, by simp only [Opens.coe_top, Set.subset_univ]⟩
  have ht : IsTerminal top := IsTerminal.ofUniqueHom
    (fun j => homOfLE (show j ≤ top from le_top (a := j.1))) fun _ _ => Subsingleton.elim _ _
  obtain ⟨e⟩ := sectionsSupportedIn_top F
  exact ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal ht _⟩ ≪≫ e⟩

end Support

/-- `χ_W(W)` is a point. -/
theorem characteristicSheaf_self {X : TopCat.{u}} (W : Opens X) :
    Nonempty ((TopCat.Presheaf.characteristicSheaf W).obj (op W) _⦋0⦌) :=
  ⟨ULift.up (PLift.up le_rfl)⟩

/-- Non-instance: `χ_W(X)` is empty when `W ≠ X`. -/
theorem characteristicSheaf_top {X : TopCat.{u}} (W : Opens X) (hW : W ≠ ⊤) :
    IsEmpty ((TopCat.Presheaf.characteristicSheaf W).obj (op ⊤) _⦋0⦌) :=
  ⟨fun p => hW (top_le_iff.1 (ULift.down p).down)⟩

/-- Degenerate case: `χ_W(∅)` is a point for every `W`, including `W = ∅`. -/
theorem characteristicSheaf_bot {X : TopCat.{u}} (W : Opens X) :
    Nonempty ((TopCat.Presheaf.characteristicSheaf W).obj (op ⊥) _⦋0⦌) :=
  ⟨ULift.up (PLift.up bot_le)⟩

/-- `f_!` sends the trivial retract `X = X = X` to one whose retraction `Y ∪_X X → Y` is iso. -/
theorem isIso_pushforward_trivial {X Y : Type u} (f : X ⟶ Y) :
    IsIso
      ((RetractiveObject.pushforward f).obj (Over.mk (𝟙 (Under.mk (𝟙 X))))).hom.right := by
  set E := (RetractiveObject.pushforward f).obj (Over.mk (𝟙 (Under.mk (𝟙 X))))
  have : IsIso E.left.hom := by
    have : IsIso (Under.mk (𝟙 X)).hom := by dsimp; infer_instance
    exact (inferInstance : IsIso (pushout.inr (Under.mk (𝟙 X)).hom f))
  have : IsIso (E.left.hom ≫ E.hom.right) := by rw [Under.w E.hom]; dsimp; infer_instance
  exact IsIso.of_isIso_comp_left E.left.hom _

/-- `f^*` sends the trivial retract `Y = Y = Y` to one whose retraction `Y ×_Y X → X` is iso. -/
theorem isIso_pullback_trivial {X Y : Type u} (f : X ⟶ Y) :
    IsIso ((RetractiveObject.pullback f).obj (Over.mk (𝟙 (Under.mk (𝟙 Y))))).hom.right := by
  have : IsIso ((Over.post (Under.map f)).obj (Over.mk (𝟙 (Under.mk (𝟙 Y))))).hom :=
    (inferInstance : IsIso ((Under.map f).map (𝟙 (Under.mk (𝟙 Y)))))
  have : IsIso ((RetractiveObject.pullback f).obj (Over.mk (𝟙 (Under.mk (𝟙 Y))))).hom :=
    (inferInstance : IsIso (pullback.snd
      ((Over.post (Under.map f)).obj (Over.mk (𝟙 (Under.mk (𝟙 Y))))).hom
      (Under.homMk f (by simp) : Under.mk (𝟙 X) ⟶ (Under.map f).obj (Under.mk (𝟙 Y)))))
  exact (inferInstance : IsIso
    ((Under.forget X).map
      ((RetractiveObject.pullback f).obj (Over.mk (𝟙 (Under.mk (𝟙 Y))))).hom))

/-- The non-trivial retract `* → Bool → *` of the point: inclusion `true`, the unique
retraction. -/
def boolRetract : RetractiveObject (PUnit : Type) :=
  Over.mk (Under.homMk (TypeCat.ofHom fun _ => PUnit.unit) (by ext; rfl) :
    Under.mk (TypeCat.ofHom fun _ : PUnit => true) ⟶ Under.mk (𝟙 PUnit))

/-- The retraction `Bool → *` of `boolRetract` is not an isomorphism. -/
theorem not_isIso_boolRetract_hom : ¬ IsIso boolRetract.hom.right := fun h => by
  have hinj := (mono_iff_injective boolRetract.hom.right).1 inferInstance
  exact Bool.noConfusion (hinj (a₁ := true) (a₂ := false) rfl)

/-- `f_! = 𝟙_!` keeps the non-trivial retract `* → Bool → *`: the retraction of
`𝟙_!(Bool)` is not an isomorphism (`𝟙_!` is the identity, up to isomorphism). -/
theorem not_isIso_pushforward_id_boolRetract :
    ¬ IsIso ((RetractiveObject.pushforward (𝟙 (PUnit : Type))).obj boolRetract).hom.right := by
  intro h
  have e : pushout.inl _ _ ≫
      ((RetractiveObject.pushforward (𝟙 (PUnit : Type))).obj boolRetract).hom.right =
        boolRetract.hom.right ≫ 𝟙 _ := by
    change pushout.inl _ _ ≫ ((Under.pushout (𝟙 (PUnit : Type))).map boolRetract.hom).right ≫
      pushout.desc (𝟙 _) (𝟙 _) _ = _
    simp only [Under.pushout_map, Under.homMk_right]
    erw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, Category.comp_id]
  have : IsIso (pushout.inl boolRetract.left.hom (𝟙 (PUnit : Type))) := inferInstance
  have : IsIso (pushout.inl _ _ ≫
      ((RetractiveObject.pushforward (𝟙 (PUnit : Type))).obj boolRetract).hom.right) :=
    IsIso.comp_isIso' inferInstance h
  rw [e, Category.comp_id] at this
  exact not_isIso_boolRetract_hom this

/-- `f^* = 𝟙^*` keeps the non-trivial retract `* → Bool → *`: the retraction of
`𝟙^*(Bool)` is not an isomorphism (`𝟙^*` is the identity, up to isomorphism). -/
theorem not_isIso_pullback_id_boolRetract :
    ¬ IsIso ((RetractiveObject.pullback (𝟙 (PUnit : Type))).obj boolRetract).hom.right := by
  intro h
  let P := (Over.post (Under.map (𝟙 (PUnit : Type)))).obj boolRetract
  let g : Under.mk (𝟙 (PUnit : Type)) ⟶
      (Under.map (𝟙 (PUnit : Type))).obj (Under.mk (𝟙 PUnit)) :=
    Under.homMk (𝟙 PUnit) (by ext; rfl)
  have : IsIso ((Under.forget _).map g) := inferInstanceAs (IsIso (𝟙 (PUnit : Type)))
  have : IsIso g := isIso_of_reflects_iso g (Under.forget _)
  have hsnd : IsIso (pullback.snd P.hom g).right := h
  have : IsIso (pullback.fst P.hom g).right :=
    inferInstanceAs (IsIso ((Under.forget _).map (pullback.fst P.hom g)))
  have e : (pullback.fst P.hom g).right ≫ P.hom.right = (pullback.snd P.hom g).right :=
    (congrArg Under.Hom.right (pullback.condition (f := P.hom) (g := g))).trans
      (Category.comp_id _)
  have : IsIso P.hom.right := by
    rw [(IsIso.eq_inv_comp _).2 e]
    exact IsIso.comp_isIso' inferInstance hsnd
  exact not_isIso_boolRetract_hom this

/-- The fold retract `Bool → Bool ⊔ Bool → Bool` over `Bool`: inclusion of the left summand,
retraction the fold map `Sum.elim id id` (the retractive space `X ⊔ X` over `X`). -/
def foldRetract : RetractiveObject (Bool : Type) :=
  Over.mk (Under.homMk (TypeCat.ofHom (Sum.elim id id)) (by ext; rfl) :
    Under.mk (TypeCat.ofHom (Sum.inl : Bool → Bool ⊕ Bool)) ⟶ Under.mk (𝟙 Bool))

/-- The retract diagram `Bool → Bool ⊔ Bool → Bool` (inclusion `inl`, retraction the fold), an
object of `Fun(Δ²/Δ^{0,2}, Set)` over the two-point set.
See more: Barwick, Spectral Mackey functors I, Notation C.2. -/
def foldDiagram : RetractDiagram Type :=
  ⟨Bool, foldRetract⟩

/-- The swap automorphism of the fold diagram: `not : Bool → Bool` on the base and `not ⊔ not`
on `Bool ⊔ Bool`, commuting with the inclusion `inl` and the fold retraction.
See more: Barwick, Spectral Mackey functors I, Notation C.2. -/
def foldSwap : RetractDiagram.Hom foldDiagram foldDiagram where
  base := TypeCat.ofHom not
  total := TypeCat.ofHom (Sum.map not not)
  comm_incl := by ext; rfl
  comm_retr := by ext (x | x) <;> rfl

/-- The fold retraction `Bool ⊔ Bool → Bool` is not an isomorphism: the diagram is not
trivial. -/
theorem not_isIso_foldRetract_hom : ¬ IsIso foldDiagram.diagram.hom.right := fun h => by
  have hinj := (mono_iff_injective foldDiagram.diagram.hom.right).1 inferInstance
  exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl true) (a₂ := Sum.inr true) rfl)

/-- The swap `foldSwap` is not the identity of the fold diagram. -/
theorem foldSwap_ne_id : foldSwap ≠ 𝟙 foldDiagram := fun h => by
  have := congrArg (fun f : RetractDiagram.Hom foldDiagram foldDiagram => f.base true) h
  exact Bool.noConfusion this

/-- Non-instance: no endomorphism of the fold diagram has total map `Sum.swap`, which commutes
with the fold retraction but not with the inclusion `inl`. -/
theorem not_exists_hom_swap :
    ¬ ∃ f : foldDiagram ⟶ foldDiagram, f.total = TypeCat.ofHom Sum.swap := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun g => g true) f.comm_incl
  rw [hf] at h
  exact Sum.inr_ne_inl h

/-- Non-instance: no endomorphism of the fold diagram has total map `Sum.map id not`, which
commutes with the inclusion `inl` but not with the fold retraction. -/
theorem not_exists_hom_map_id_not :
    ¬ ∃ f : foldDiagram ⟶ foldDiagram, f.total = TypeCat.ofHom (Sum.map id not) := by
  rintro ⟨f, hf⟩
  have h₁ := congrArg (fun g => g (Sum.inr true)) f.comm_retr
  have h₂ := congrArg (fun g => g (Sum.inl true)) f.comm_retr
  rw [hf] at h₁ h₂
  exact Bool.false_ne_true (h₁.trans h₂.symm)

/-- The fibre inclusion lands over `X`: `p ∘ ι_X = X` on objects. -/
theorem proj_obj_toRetractDiagram {C : Type u} [Category.{v} C] (X : C)
    (E : RetractiveObject X) :
    RetractDiagram.proj.obj ((RetractiveObject.toRetractDiagram X).obj E) = X := rfl

/-- ... and on maps: `p (ι_X φ) = 𝟙 X`. -/
theorem proj_map_toRetractDiagram {C : Type u} [Category.{v} C] (X : C)
    {E E' : RetractiveObject X} (φ : E ⟶ E') :
    RetractDiagram.proj.map ((RetractiveObject.toRetractDiagram X).map φ) = 𝟙 X := rfl

/-- For the identity adjunction the push-pull map `A ×_B Z → A ×_B Z` is an isomorphism for
every `α` (the trivial constant-shape case of HA A.1.9); this checks the counit component `pr₁
≫ ε_A`. -/
theorem isIso_pushPull_adjunction_id {C : Type*} [Category C] [HasPullbacks C] {A B Z : C}
    (α : A ⟶ B) (β : Z ⟶ B) : IsIso ((Adjunction.id (C := C)).pushPull α β) := by
  have h : β = (𝟭 C).map β ≫ (Adjunction.id (C := C)).counit.app B :=
    (Category.comp_id β).symm
  have e : (Adjunction.id (C := C)).pushPull α β = (pullback.congrHom rfl h).hom := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, pullback.lift_fst]
      rfl
    · erw [pullback.lift_snd, pullback.lift_snd]
      exact (Category.comp_id _).symm
  rw [e]
  infer_instance

/-- Degenerate case `α = id_B`: the push-pull map `π_!(π^*B ×_{π^*B} Z) → B ×_B π_!Z` is an
isomorphism for every adjunction. -/
theorem isIso_pushPull_id_left {C 𝒳 : Type*} [Category C] [Category 𝒳] [HasPullbacks C]
    [HasPullbacks 𝒳] {L : 𝒳 ⥤ C} {R : C ⥤ 𝒳} (adj : L ⊣ R) {B : C} {Z : 𝒳}
    (β : Z ⟶ R.obj B) : IsIso (adj.pushPull (𝟙 B) β) := by
  have : IsIso (adj.pushPull (𝟙 B) β ≫ pullback.snd _ _) := by
    rw [Adjunction.pushPull, pullback.lift_snd]; infer_instance
  exact IsIso.of_isIso_comp_right _ (pullback.snd _ _)

/-- A compact of the one-point compactification of `ℕ` whose interior holds `∞` misses only
finitely many naturals. -/
theorem onePoint_compl_finite (K' : Compacts (OnePoint ℕ))
    (h : OnePoint.infty ∈ interior (K' : Set (OnePoint ℕ))) :
    (Set.ofPred fun n : ℕ => (n : OnePoint ℕ) ∉ (K' : Set (OnePoint ℕ))).Finite :=
  ((OnePoint.isOpen_iff_of_mem h).1 isOpen_interior).2.finite_of_discrete.subset
    fun _ hn hn' => hn (interior_subset hn')

/-- The presheaf of continuous `Bool`-valued functions on compacts, `K ↦ C(K, Bool)`, with
restriction maps. -/
def compactsContBool (X : Type) [TopologicalSpace X] : (Compacts X)ᵒᵖ ⥤ Type where
  obj K := C(↥(K.unop : Set X), Bool)
  map h := TypeCat.ofHom fun f =>
    f.comp ⟨Set.inclusion (SetLike.coe_subset_coe.2 (leOfHom h.unop)), continuous_inclusion _⟩

open Classical in
/-- On a locally compact Hausdorff space a continuous `Bool`-valued function on a compact `K`
extends to a compact neighbourhood of `K`: the two fibres are disjoint compacts, separated by
disjoint opens `U, V`, and a compact neighbourhood inside `U ∪ V` carries `x ↦ (x ∈ U)`. -/
theorem exists_contBool_ext {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : Compacts X) (f : C(↥(K : Set X), Bool)) :
    ∃ (L : Compacts X) (hL : (K : Set X) ⊆ interior L) (g : C(↥(L : Set X), Bool)),
      ∀ x : ↥(K : Set X), g ⟨x.1, interior_subset (hL x.2)⟩ = f x := by
  have := isCompact_iff_compactSpace.mp K.isCompact
  have hA : IsCompact (Subtype.val '' (f ⁻¹' {true}) : Set X) :=
    (isClosed_singleton.preimage f.continuous).isCompact.image continuous_subtype_val
  have hB : IsCompact (Subtype.val '' (f ⁻¹' {false}) : Set X) :=
    (isClosed_singleton.preimage f.continuous).isCompact.image continuous_subtype_val
  have hAB : Disjoint (Subtype.val '' (f ⁻¹' {true}) : Set X)
      (Subtype.val '' (f ⁻¹' {false})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have e : b = a := Subtype.ext hab
    subst e
    exact absurd ((show f b = true from ha).symm.trans hb) (by decide)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hAB
  have hKUV : (K : Set X) ⊆ U ∪ V := fun x hx => by
    cases h : f ⟨x, hx⟩
    · exact Or.inr (hBV ⟨⟨x, hx⟩, h, rfl⟩)
    · exact Or.inl (hAU ⟨⟨x, hx⟩, h, rfl⟩)
  obtain ⟨L, hLc, hKL, hLUV⟩ := exists_compact_between K.isCompact (hU.union hV) hKUV
  have hg : Continuous fun x : ↥L => decide (x.1 ∈ U) := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have e : (fun x : ↥L => decide (x.1 ∈ U)) ⁻¹' {false} = Subtype.val ⁻¹' V := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not]
        exact ⟨fun hx => (hLUV x.2).resolve_left hx,
          fun hx hxU => Set.disjoint_left.1 hUV hxU hx⟩
      rw [e]
      exact hV.preimage continuous_subtype_val
    · have e : (fun x : ↥L => decide (x.1 ∈ U)) ⁻¹' {true} = Subtype.val ⁻¹' U := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      rw [e]
      exact hU.preimage continuous_subtype_val
  refine ⟨⟨L, hLc⟩, hKL, ⟨_, hg⟩, fun x => ?_⟩
  show decide (x.1 ∈ U) = f x
  cases h : f x
  · exact decide_eq_false fun hxU => Set.disjoint_left.1 hUV hxU (hBV ⟨x, h, rfl⟩)
  · exact decide_eq_true (hAU ⟨x, h, rfl⟩)

/-- Two continuous `Bool`-valued functions on compact neighbourhoods `L, L'` of `K` that agree on
`K` agree on a smaller compact neighbourhood of `K` (the set where they agree is a neighbourhood
of `K`, and compact neighbourhoods are cofinal). -/
theorem exists_contBool_agree {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    (K L L' : Compacts X) (hL : (K : Set X) ⊆ interior L)
    (hL' : (K : Set X) ⊆ interior L') (g : C(↥(L : Set X), Bool))
    (g' : C(↥(L' : Set X), Bool))
    (h : ∀ x : ↥(K : Set X),
      g ⟨x.1, interior_subset (hL x.2)⟩ = g' ⟨x.1, interior_subset (hL' x.2)⟩) :
    ∃ (M : Compacts X) (_ : (K : Set X) ⊆ interior M) (hML : M ≤ L) (hML' : M ≤ L'),
      ∀ y : ↥(M : Set X), g ⟨y.1, hML y.2⟩ = g' ⟨y.1, hML' y.2⟩ := by
  let W : Set X := Set.ofPred fun y =>
    ∃ (hy : y ∈ (L : Set X)) (hy' : y ∈ (L' : Set X)), g ⟨y, hy⟩ = g' ⟨y, hy'⟩
  have hKW : (K : Set X) ⊆ interior W := by
    intro x hx
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
      ((isOpen_discrete {g ⟨x, interior_subset (hL hx)⟩}).preimage g.continuous)
    obtain ⟨O', hO', hOe'⟩ := isOpen_induced_iff.1
      ((isOpen_discrete {g' ⟨x, interior_subset (hL' hx)⟩}).preimage g'.continuous)
    refine mem_interior.2 ⟨O ∩ interior L ∩ (O' ∩ interior L'), ?_,
      (hO.inter isOpen_interior).inter (hO'.inter isOpen_interior), ?_⟩
    · rintro y ⟨⟨hyO, hyL⟩, hyO', hyL'⟩
      have e1 : g ⟨y, interior_subset hyL⟩ = g ⟨x, interior_subset (hL hx)⟩ := by
        have hm : (⟨y, interior_subset hyL⟩ : ↥(L : Set X)) ∈ Subtype.val ⁻¹' O := hyO
        rw [hOe] at hm
        exact hm
      have e2 : g' ⟨y, interior_subset hyL'⟩ = g' ⟨x, interior_subset (hL' hx)⟩ := by
        have hm : (⟨y, interior_subset hyL'⟩ : ↥(L' : Set X)) ∈ Subtype.val ⁻¹' O' := hyO'
        rw [hOe'] at hm
        exact hm
      exact ⟨interior_subset hyL, interior_subset hyL', e1.trans ((h ⟨x, hx⟩).trans e2.symm)⟩
    · have h1 : (⟨x, interior_subset (hL hx)⟩ : ↥(L : Set X)) ∈ Subtype.val ⁻¹' O := by
        rw [hOe]; exact rfl
      have h2 : (⟨x, interior_subset (hL' hx)⟩ : ↥(L' : Set X)) ∈ Subtype.val ⁻¹' O' := by
        rw [hOe']; exact rfl
      exact ⟨⟨h1, hL hx⟩, h2, hL' hx⟩
  obtain ⟨M, hMc, hKM, hMW⟩ := exists_compact_between K.isCompact isOpen_interior hKW
  refine ⟨⟨M, hMc⟩, hKM, fun y hy => (interior_subset (hMW hy)).1,
    fun y hy => (interior_subset (hMW hy)).2.1, fun y => ?_⟩
  exact (interior_subset (hMW y.2)).2.2

/-- On every locally compact Hausdorff space the constant functor at a point is a K-sheaf: the
index of the colimit clause is nonempty (each compact has a compact neighbourhood) and directed
by `⊔`. It widens the standing compact-space row `isKSheaf_const_punit`. -/
theorem isKSheaf_const_punit_regime (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : IsKSheaf ((Functor.const (Compacts X)ᵒᵖ).obj PUnit.{1}) where
  isTerminal_bot := ⟨Types.isTerminalPUnit⟩
  isPullback _ _ := IsPullback.of_id_fst
  isColimit K := by
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset K.isCompact
    let j₀ : {K' : Compacts X // (K : Set X) ⊆ interior K'} := ⟨⟨L, hL⟩, hKL⟩
    have hmono (s : Cocone ((Monotone.functor (f := fun K' : {K' : Compacts X //
        (K : Set X) ⊆ interior K'} => K'.1) (Subtype.mono_coe _)).op ⋙
          (Functor.const (Compacts X)ᵒᵖ).obj PUnit.{1}))
        (a b : {K' : Compacts X // (K : Set X) ⊆ interior K'}) (hab : a ≤ b) :
        s.ι.app (op a) = s.ι.app (op b) := by
      have h := s.ι.naturality (homOfLE hab).op
      simp only [Functor.comp_map, Functor.const_obj_map] at h
      exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
    refine ⟨{ desc := fun s => s.ι.app (op j₀)
              fac := fun s j => ?_
              uniq := fun s m hm => ?_ }⟩
    · let k : {K' : Compacts X // (K : Set X) ⊆ interior K'} :=
        ⟨j.unop.1 ⊔ j₀.1, j.unop.2.trans (interior_mono (SetLike.coe_subset_coe.2 le_sup_left))⟩
      have e : s.ι.app j = s.ι.app (op j₀) :=
        (hmono s j.unop k (show j.unop.1 ≤ j.unop.1 ⊔ j₀.1 from le_sup_left)).trans
          (hmono s j₀ k (show j₀.1 ≤ j.unop.1 ⊔ j₀.1 from le_sup_right)).symm
      exact (Category.id_comp _).trans e.symm
    · exact (Category.id_comp m).symm.trans (hm (op j₀))

/-- Non-instance: on a locally compact Hausdorff space a constant functor at a two-element set is
not a K-sheaf (`F(∅)` not final). -/
theorem not_isKSheaf_const_bool_regime (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : ¬ IsKSheaf ((Functor.const (Compacts X)ᵒᵖ).obj Bool) := by
  rintro ⟨⟨t⟩, -, -⟩
  have e := (t.uniqueUpToIso Types.isTerminalPUnit).toEquiv
  have h : (true : Bool) = false := e.injective (Subsingleton.elim _ _)
  cases h

open Classical in
/-- Non-instance in the regime (fails condition (iii) only): `K ↦ (K → Bool)` on the one-point
compactification of `ℕ` is not a K-sheaf. Every compact neighbourhood of `∞` holds all but
finitely many naturals; the constant `true` and the function that is `false` off `∞` agree on
`{∞}` but differ on infinitely many points of every such neighbourhood, so `F({∞}) = Bool` is not
the colimit. -/
theorem not_isKSheaf_compactsFun_onePoint : ¬ IsKSheaf (compactsFun (OnePoint ℕ) Bool) := by
  rintro ⟨-, -, h⟩
  obtain ⟨hc⟩ := h ⟨{OnePoint.infty}, isCompact_singleton⟩
  let ev (K' : Compacts (OnePoint ℕ)) (f : ↥(K' : Set (OnePoint ℕ)) → Bool) : Prop :=
    (Set.ofPred fun n : ℕ =>
      ∃ hn : (n : OnePoint ℕ) ∈ (K' : Set (OnePoint ℕ)), f ⟨n, hn⟩ = false).Finite
  have hev (K' K'' : Compacts (OnePoint ℕ)) (hle : K' ≤ K'')
      (hK' : OnePoint.infty ∈ interior (K' : Set (OnePoint ℕ)))
      (f : ↥(K'' : Set (OnePoint ℕ)) → Bool) :
      ev K' (fun x => f ⟨x.1, hle x.2⟩) = ev K'' f := by
    refine propext ⟨fun h1 => ?_, fun h2 => h2.subset fun n ⟨hn, hf⟩ => ⟨hle hn, hf⟩⟩
    refine (h1.union (onePoint_compl_finite K' hK')).subset ?_
    rintro n ⟨hn, hf⟩
    by_cases hn' : (n : OnePoint ℕ) ∈ (K' : Set (OnePoint ℕ))
    · exact Or.inl ⟨hn', hf⟩
    · exact Or.inr hn'
  let c : Cocone ((Monotone.functor (f := fun K' : {K' : Compacts (OnePoint ℕ) //
      (({OnePoint.infty} : Set (OnePoint ℕ))) ⊆ interior K'} => K'.1) (Subtype.mono_coe _)).op ⋙
        compactsFun (OnePoint ℕ) Bool) :=
    { pt := Prop
      ι := { app := fun j => TypeCat.ofHom (ev j.unop.1)
             naturality := fun j j' g => ConcreteCategory.hom_ext _ _ fun f =>
               hev j'.unop.1 j.unop.1 (leOfHom g.unop) (j'.unop.2 (Set.mem_singleton _)) f } }
  let top : {K' : Compacts (OnePoint ℕ) // (({OnePoint.infty} : Set (OnePoint ℕ))) ⊆
      interior K'} := ⟨⊤, by simp⟩
  let f₁ : ↥((⊤ : Compacts (OnePoint ℕ)) : Set (OnePoint ℕ)) → Bool := fun _ => true
  let f₂ : ↥((⊤ : Compacts (OnePoint ℕ)) : Set (OnePoint ℕ)) → Bool :=
    fun x => if x.1 = OnePoint.infty then true else false
  have hr : (Compacts.nbhdCocone (compactsFun (OnePoint ℕ) Bool)
      ⟨{OnePoint.infty}, isCompact_singleton⟩).ι.app (op top) f₁ =
      (Compacts.nbhdCocone (compactsFun (OnePoint ℕ) Bool)
        ⟨{OnePoint.infty}, isCompact_singleton⟩).ι.app (op top) f₂ := by
    funext ⟨y, hy⟩
    have hy' : y = OnePoint.infty := hy
    subst hy'
    exact (if_pos rfl).symm
  have hE : ev ⊤ f₁ = ev ⊤ f₂ :=
    (congrArg (fun φ => φ f₁) (hc.fac c (op top))).symm.trans
      ((congrArg (hc.desc c) hr).trans (congrArg (fun φ => φ f₂) (hc.fac c (op top))))
  have hf₁ : ev ⊤ f₁ := Set.finite_empty.subset fun _ ⟨_, h⟩ => Bool.noConfusion h
  refine Set.infinite_univ ((hE ▸ hf₁ : ev ⊤ f₂).subset fun n _ => ⟨by simp, ?_⟩)
  exact if_neg (OnePoint.coe_ne_infty n)

open Classical in
/-- On a locally compact Hausdorff space `K ↦ C(K, Bool)` is a K-sheaf: `C(∅, Bool)` is a point,
continuous functions glue along the closed cover `K, K'` of `K ∪ K'`, and every continuous
function on `K` extends to a compact neighbourhood, two extensions agreeing on a smaller one. -/
theorem isKSheaf_compactsContBool (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : IsKSheaf (compactsContBool X) where
  isTerminal_bot := by
    have : IsEmpty ((⊥ : Compacts X) : Set X) := by
      rw [Compacts.coe_bot]; infer_instance
    have u : Unique (C(↥((⊥ : Compacts X) : Set X), Bool)) :=
      ⟨⟨ContinuousMap.const _ true⟩, fun f => ContinuousMap.ext fun x => isEmptyElim x⟩
    have : Unique ((compactsContBool X).obj (op ⊥)) := u
    exact ⟨Types.isTerminalPUnit.ofIso (Equiv.equivPUnit _).symm.toIso⟩
  isPullback K K' := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, fun (f g : C(↥((K ⊔ K' : Compacts X) : Set X), Bool)) ⟨h₁, h₂⟩ => ?_,
      fun (f₁ : C(↥(K : Set X), Bool)) (f₂ : C(↥(K' : Set X), Bool)) h => ?_⟩
    · refine ContinuousMap.ext fun ⟨x, hx⟩ => ?_
      rcases (Compacts.coe_sup K K' ▸ hx : x ∈ (K : Set X) ∪ K') with hx' | hx'
      · exact congrArg (fun φ : C(↥(K : Set X), Bool) => φ ⟨x, hx'⟩) h₁
      · exact congrArg (fun φ : C(↥(K' : Set X), Bool) => φ ⟨x, hx'⟩) h₂
    · let G : X → Bool := fun x => if hx : x ∈ (K : Set X) then f₁ ⟨x, hx⟩ else
        if hx' : x ∈ (K' : Set X) then f₂ ⟨x, hx'⟩ else false
      have hG₂ (x : X) (hx : x ∈ (K' : Set X)) : G x = f₂ ⟨x, hx⟩ := by
        by_cases hxK : x ∈ (K : Set X)
        · exact (dif_pos hxK).trans
            (congrArg (fun φ : C(↥((K ⊓ K' : Compacts X) : Set X), Bool) => φ ⟨x, hxK, hx⟩) h)
        · exact (dif_neg hxK).trans (dif_pos hx)
      have hGK : ContinuousOn G K := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert f₁.continuous using 1
        funext ⟨x, hx⟩
        show G x = f₁ ⟨x, hx⟩
        exact dif_pos hx
      have hGK' : ContinuousOn G K' := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert f₂.continuous using 1
        funext ⟨x, hx⟩
        exact hG₂ x hx
      have hG := hGK.union_of_isClosed hGK' K.isCompact.isClosed K'.isCompact.isClosed
      rw [continuousOn_iff_continuous_domRestrict] at hG
      refine ⟨(⟨_, hG⟩ : C(↥((K ⊔ K' : Compacts X) : Set X), Bool)), ?_, ?_⟩
      · refine ContinuousMap.ext fun x => ?_
        exact dif_pos x.2
      · refine ContinuousMap.ext fun x => ?_
        exact hG₂ x.1 x.2
  isColimit K := by
    choose L hL g hg using fun f => exists_contBool_ext K f
    have key (s : Cocone ((Monotone.functor (f := fun K' : {K' : Compacts X //
        (K : Set X) ⊆ interior K'} => K'.1) (Subtype.mono_coe _)).op ⋙ compactsContBool X))
        (j j' : {K' : Compacts X // (K : Set X) ⊆ interior K'})
        (a : C(↥(j.1 : Set X), Bool)) (a' : C(↥(j'.1 : Set X), Bool))
        (h : ∀ x : ↥(K : Set X), a ⟨x.1, interior_subset (j.2 x.2)⟩ =
          a' ⟨x.1, interior_subset (j'.2 x.2)⟩) :
        s.ι.app (op j) a = s.ι.app (op j') a' := by
      obtain ⟨M, hM, hML, hML', hagree⟩ := exists_contBool_agree K j.1 j'.1 j.2 j'.2 a a' h
      let m : {K' : Compacts X // (K : Set X) ⊆ interior K'} := ⟨M, hM⟩
      have n1 := congrArg (fun φ => φ a) (s.ι.naturality (homOfLE (show m ≤ j from hML)).op)
      have n2 := congrArg (fun φ => φ a') (s.ι.naturality (homOfLE (show m ≤ j' from hML')).op)
      refine n1.symm.trans (Eq.trans ?_ n2)
      exact congrArg (s.ι.app (op m)) (ContinuousMap.ext fun y => hagree y)
    refine ⟨{ desc := fun s => TypeCat.ofHom fun f => s.ι.app (op ⟨L f, hL f⟩) (g f)
              fac := fun s j => ConcreteCategory.hom_ext _ _ fun a => ?_
              uniq := fun s m hm => ConcreteCategory.hom_ext _ _ fun f => ?_ }⟩
    · exact key s ⟨L _, hL _⟩ j.unop (g _) a fun x => hg _ x
    · have e : ((Compacts.nbhdCocone (compactsContBool X) K).ι.app (op ⟨L f, hL f⟩)) (g f) =
          f :=
        ContinuousMap.ext fun x => hg f x
      exact (congrArg (fun z => m z) e).symm.trans
        (congrArg (fun φ => φ (g f)) (hm (op ⟨L f, hL f⟩)))

/-- Coverage: `K ↦ C(K, Bool)` on the one-point compactification of `ℕ` is a K-sheaf; condition
(iii) is met at the non-isolated point `∞`, whose compact neighbourhoods are the cofinite sets
holding `∞`. -/
theorem isKSheaf_continuousBool_onePoint : IsKSheaf (compactsContBool (OnePoint ℕ)) :=
  isKSheaf_compactsContBool (OnePoint ℕ)

section SupportRegime

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasKernels C]

/-- Degenerate case: sections supported in `∅` vanish, `Γ_∅(U; F) = 0`, on a locally compact
Hausdorff space. -/
theorem isZero_sectionsSupportedIn_bot_regime {X : TopCat.{u}} [T2Space X]
    [LocallyCompactSpace X] (F : X.Presheaf C) (U : Opens X) :
    IsZero (TopCat.Presheaf.sectionsSupportedIn F U ⊥) := by
  have h : TopCat.Presheaf.diffCompact U ⊥ = U :=
    Opens.ext (by simp [TopCat.Presheaf.diffCompact])
  have : IsIso (F.map (homOfLE
      (show TopCat.Presheaf.diffCompact U ⊥ ≤ U from Set.sdiff_subset)).op) := by
    rw [show homOfLE _ = eqToHom h from Subsingleton.elim _ _]; infer_instance
  exact isZero_kernel_of_mono _

/-- Degenerate case: `Γ_c(∅; F) = 0` on a locally compact Hausdorff space.
-/
theorem isZero_compactlySupportedSections_bot_regime {X : TopCat.{u}} [T2Space X]
    [LocallyCompactSpace X] [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C) :
    IsZero (TopCat.Presheaf.compactlySupportedSections F ⊥) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun j => ?_
  have hj : j.1 = ⊥ := Compacts.ext
    ((Set.subset_empty_iff.1 (j.2.trans Opens.coe_bot.subset)).trans Compacts.coe_bot.symm)
  have hz : IsZero (TopCat.Presheaf.sectionsSupportedIn F ⊤ j.1) := by
    rw [hj]; exact isZero_sectionsSupportedIn_bot_regime F ⊤
  exact hz.eq_of_src _ _

/-- `Γ_c(•; F)` sends `U ⊆ U'` to the map of colimits that is the identity on each `Γ_K(X; F)`,
on a locally compact Hausdorff space. -/
theorem ι_compactlySupportedSectionsFunctor_map_regime {X : TopCat.{u}} [T2Space X]
    [LocallyCompactSpace X] [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C) {U U' : Opens X}
    (h : U ≤ U') (K : {K : Compacts X // (K : Set X) ⊆ U}) :
    colimit.ι (TopCat.Presheaf.compactsInclusion (le_top : U ≤ ⊤) ⋙
        TopCat.Presheaf.supportedSectionsDiagram F ⊤) K ≫
      (TopCat.Presheaf.compactlySupportedSectionsFunctor F).map (homOfLE h) =
    colimit.ι (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙
      TopCat.Presheaf.supportedSectionsDiagram F ⊤) ⟨K.1, K.2.trans h⟩ :=
  colimit.ι_pre (TopCat.Presheaf.compactsInclusion (le_top : U' ≤ ⊤) ⋙
    TopCat.Presheaf.supportedSectionsDiagram F ⊤) (TopCat.Presheaf.compactsInclusion h) K

end SupportRegime

end TransferSanity
