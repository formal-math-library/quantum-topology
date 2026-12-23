import Canon.ClassicalLanglands.DiscAroundTuple
import Canon.Lemmas.AlgebraicGeometry.InfinitesimalNeighbourhood
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Curve
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Divisor
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.HomExt
import Canon.Lemmas.ClassicalLanglands.DoublePoint
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscRepeated
import Canon.Lemmas.SatakeTheory.Factorisation.DiscSplit
import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Tests of the disc around a tuple

Besides general properties and the base as its own point, the rational point of the double
point: its disc is the double point itself, with more functions than the graph, and no inclusion of
it is constant. Disjoint points have disjoint discs, and a repeated point has the disc of the point.
Around a point that does not move on a smooth projective curve the functions are the power series,
also as a topological ring. The disc has exactly one inclusion on such a curve and on every affine
scheme, and at most one wherever the union of the graphs is affine; effective Cartier divisors have
isomorphic inverse images in it.
-/

namespace ClassicalLanglands.DiscAroundTupleSanity

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

variable {B : Scheme.{u}} {X S : Over B} {ι κ : Type v} [Fintype ι] [Fintype κ]

/-- The ideal of the empty family is the unit ideal. -/
theorem graphsIdeal_empty (x : PEmpty.{1} → (S ⟶ X)) : graphsIdeal x = ⊤ := by
  simp [graphsIdeal]

/-- One point gives the ideal of its graph, and a union of families the product. -/
theorem graphsIdeal_sum (x : ι → (S ⟶ X)) (y : κ → (S ⟶ X)) (p : S ⟶ X) :
    graphsIdeal (fun _ : Unit ↦ p) = (pullback.lift p.left (𝟙 S.left) (by simp)).ker ∧
      graphsIdeal (Sum.elim x y) = graphsIdeal x * graphsIdeal y := by
  simp [graphsIdeal, Fintype.prod_sum_type]

/-- The ideal lies in the ideal of each graph, and contains a power of their intersection: the
completions along the sum and along the union of the graphs agree. -/
theorem graphsIdeal_sandwich (x : ι → (S ⟶ X)) (i : ι)
    (J : (pullback X.hom S.hom).IdealSheafData)
    (hJ : ∀ j, J ≤ (pullback.lift (x j).left (𝟙 S.left) (by simp)).ker) :
    graphsIdeal x ≤ (pullback.lift (x i).left (𝟙 S.left) (by simp)).ker ∧
      J ^ Fintype.card ι ≤ graphsIdeal x := by
  classical
  constructor
  · rw [graphsIdeal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact fun U ↦ by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      exact Ideal.mul_le_left
  · rw [← Finset.card_univ, ← Finset.prod_const, graphsIdeal]
    exact Finset.prod_le_prod' fun j _ ↦ hJ j

/-- For a separated `X` the ideal is supported on the union of the graphs. -/
theorem graphsIdeal_support [IsSeparated X.hom] (x : ι → (S ⟶ X)) :
    ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) =
      ⋃ i, Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) :
        S.left ⟶ pullback X.hom S.hom) := by
  classical
  set σ := fun i ↦ (pullback.lift (x i).left (𝟙 S.left) (by simp) :
    S.left ⟶ pullback X.hom S.hom)
  have hσ : ∀ i, ((σ i).ker.support : Set ↑(pullback X.hom S.hom)) = Set.range (σ i) := by
    intro i
    have : IsClosedImmersion (σ i ≫ pullback.snd X.hom S.hom) := by
      rw [pullback.lift_snd]
      infer_instance
    have := IsClosedImmersion.of_comp (σ i) (pullback.snd X.hom S.hom)
    rw [Scheme.Hom.support_ker, (σ i).isClosedEmbedding.isClosed_range.closure_eq]
  have hprod : ∀ s : Finset ι, ((∏ i ∈ s, (σ i).ker).support : Set _) =
      ⋃ i ∈ s, Set.range (σ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul,
        TopologicalSpace.Closeds.coe_sup, hσ a, ih]
      simp
  simpa [graphsIdeal, σ] using hprod Finset.univ

/-- The ideals of two graphs that do not meet generate the unit ideal. -/
theorem graphsIdeal_sup_eq_top [IsSeparated X.hom] {p q : S ⟶ X} (h : Disjoint
    (Set.range (pullback.lift p.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))
    (Set.range (pullback.lift q.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))) :
    graphsIdeal (fun _ : Unit ↦ p) ⊔ graphsIdeal (fun _ : Unit ↦ q) = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup]
  refine TopologicalSpace.Closeds.ext ?_
  rw [TopologicalSpace.Closeds.coe_inf, TopologicalSpace.Closeds.coe_bot,
    ← Set.disjoint_iff_inter_eq_empty, graphsIdeal_support, graphsIdeal_support]
  exact Set.disjoint_iUnion_left.2 fun _ ↦ Set.disjoint_iUnion_right.2 fun _ ↦ h

/-- The ideal of a product of ideal sheaves on an affine open. -/
theorem ideal_prod {Y : Scheme.{u}} (I : ι → Y.IdealSheafData) (U : Y.affineOpens) :
    (∏ i, I i).ideal U = ∏ i, (I i).ideal U := by
  let φ : Y.IdealSheafData →* Ideal Γ(Y, U) :=
    { toFun := fun J ↦ J.ideal U
      map_one' := by simp [Scheme.IdealSheafData.one_eq_top]
      map_mul' := fun J K ↦ congrFun (Scheme.IdealSheafData.ideal_mul J K) U }
  exact map_prod φ _ _

/-- If the graphs do not meet, their sum is their union: the ideal is the intersection of the ideals
of the graphs. -/
theorem graphsIdeal_eq_iInf [IsSeparated X.hom] (x : ι → (S ⟶ X))
    (h : ∀ i j, i ≠ j → Disjoint
      (Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))
      (Set.range (pullback.lift (x j).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))) :
    graphsIdeal x = ⨅ i, (pullback.lift (x i).left (𝟙 S.left) (by simp)).ker := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [graphsIdeal, ideal_prod, Scheme.IdealSheafData.ideal_iInf, iInf_apply,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp
  · intro i _ j _ hij
    have := congrArg (fun I ↦ I.ideal U) (graphsIdeal_sup_eq_top (h i j hij))
    simpa [graphsIdeal, Ideal.isCoprime_iff_sup_eq] using this

/-- Naturality of the map to the spectrum of global functions, followed by a restriction. -/
theorem toSpecΓ_restriction {Y Z : Scheme.{u}} (f : Y ⟶ Z) {R : CommRingCat.{u}}
    (p : R ⟶ Γ(Z, ⊤)) (q : R ⟶ Γ(Y, ⊤)) (w : p ≫ f.appTop = q) :
    f ≫ Z.toSpecΓ ≫ Spec.map p = Y.toSpecΓ ≫ Spec.map q := by
  subst w
  simp [Scheme.toSpecΓ_naturality_assoc]

/-- The maps from the neighbourhoods to the disc are compatible. -/
theorem neighbourhoodToDisc_map (x : ι → (S ⟶ X)) {n m : ℕ} (h : n ⟶ m) :
    (graphsNeighbourhood x).map h ≫ neighbourhoodToDisc x m = neighbourhoodToDisc x n := by
  have w := limit.w ((graphsNeighbourhood x).op ⋙ Scheme.Γ) h.op
  simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, Scheme.Γ_map] at w
  exact toSpecΓ_restriction _ _ _ w

/-- With no point the disc is empty. -/
theorem affineDisc_empty (x : PEmpty.{1} → (S ⟶ X)) : IsEmpty (affineDisc x) := by
  have h : ∀ n, Subsingleton Γ((graphsNeighbourhood x).obj n, ⊤) := fun n ↦ by
    have : IsEmpty ((graphsNeighbourhood x).obj n) := by
      change IsEmpty (graphsIdeal x ^ (n + 1)).subscheme
      rw [graphsIdeal_empty, show (⊤ : (pullback X.hom S.hom).IdealSheafData) ^ (n + 1) = ⊤ from
        by rw [← Scheme.IdealSheafData.one_eq_top, one_pow]]
      infer_instance
    rw [Subsingleton.elim (⊤ : ((graphsNeighbourhood x).obj n).Opens) ⊥]
    infer_instance
  have : Subsingleton (discRing x) :=
    ⟨fun a b ↦ Concrete.limit_ext _ a b fun n ↦ (h n.unop).elim _ _⟩
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (discRing x)))

/-- Every scheme has one point over itself; its graph is everything, so its neighbourhoods do not
grow, and its disc is not empty. -/
theorem point_of_base (S : Over B) [Nonempty S.left] :
    let x : Unit → (S ⟶ Over.mk (𝟙 B)) := fun _ ↦ Over.homMk S.hom
    graphsIdeal x = ⊥ ∧ (∀ (n m : ℕ) (h : n ⟶ m), IsIso ((graphsNeighbourhood x).map h)) ∧
      Nonempty (affineDisc x) := by
  intro x
  have hI : graphsIdeal x = ⊥ := by
    have e : (pullback.lift S.hom (𝟙 S.left) (by simp) :
        S.left ⟶ pullback (Over.mk (𝟙 B)).hom S.hom) = inv (pullback.snd (𝟙 B) S.hom) :=
      IsIso.eq_inv_of_inv_hom_id (pullback.lift_snd _ _ _)
    refine le_antisymm ?_ bot_le
    simp only [graphsIdeal, Fintype.univ_unit, Finset.prod_singleton, x, Over.homMk_left, e]
    exact (Scheme.Hom.ker_eq_bot_of_isIso _).le
  have hpow : ∀ n, graphsIdeal x ^ (n + 1) = ⊥ := fun n ↦ by
    rw [hI, ← Scheme.IdealSheafData.zero_eq_bot, zero_pow (Nat.succ_ne_zero n)]
  have hiso : ∀ (n m : ℕ) (h : n ⟶ m), IsIso ((graphsNeighbourhood x).map h) := fun n m h ↦ by
    have : ∀ l, IsIso (graphsIdeal x ^ (l + 1)).subschemeι := fun l ↦ by
      rw [hpow l]
      infer_instance
    have e : (graphsNeighbourhood x).map h ≫ (graphsIdeal x ^ (m + 1)).subschemeι =
        (graphsIdeal x ^ (n + 1)).subschemeι := Scheme.IdealSheafData.inclusion_subschemeι _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (this m) (e ▸ this n)
  have : Nonempty ↥(graphsIdeal x ^ (0 + 1)).subscheme := by
    rw [hpow 0]
    have e : IsIso (pullback.snd (𝟙 B) S.hom) := inferInstance
    exact ⟨(inv (⊥ : (pullback (Over.mk (𝟙 B)).hom S.hom).IdealSheafData).subschemeι)
      ((inv (pullback.snd (𝟙 B) S.hom)) (Classical.arbitrary S.left))⟩
  exact ⟨hI, hiso,
    ⟨neighbourhoodToDisc x 0 (Classical.arbitrary ↥(graphsIdeal x ^ (0 + 1)).subscheme)⟩⟩

/-- A tower of isomorphisms has its bottom as limit. -/
theorem isIso_π_zero {C : Type*} [Category C] (F : ℕᵒᵖ ⥤ C) [HasLimit F]
    (h : ∀ n m (f : n ⟶ m), IsIso (F.map f)) : IsIso (limit.π F (op 0)) := by
  let c : Cone F :=
    { pt := F.obj (op 0)
      π :=
        { app := fun n ↦ @inv _ _ _ _ (F.map (homOfLE (Nat.zero_le n.unop)).op) (h _ _ _)
          naturality := fun n m f ↦ by
            have := h n (op 0) (homOfLE (Nat.zero_le n.unop)).op
            have := h m (op 0) (homOfLE (Nat.zero_le m.unop)).op
            rw [Functor.const_obj_map]
            erw [Category.id_comp]
            rw [IsIso.eq_inv_comp, IsIso.comp_inv_eq, ← F.map_comp]
            congr 1 } }
  refine ⟨limit.lift F c, limit.hom_ext fun n ↦ ?_, ?_⟩
  · have := h n (op 0) (homOfLE (Nat.zero_le n.unop)).op
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    exact (IsIso.comp_inv_eq _).mpr (limit.w F _).symm
  · rw [limit.lift_π]
    change @inv _ _ _ _ (F.map (homOfLE (Nat.zero_le 0)).op) (h _ _ _) = 𝟙 _
    simp

/-- Over an affine test scheme the functions on the disc of the tautological point of the base are
the functions of the test scheme, and it has exactly one inclusion. -/
theorem disc_of_point_of_base (S : Over B) [IsAffine S.left] [Nonempty S.left] :
    let x : Unit → (S ⟶ Over.mk (𝟙 B)) := fun _ ↦ Over.homMk S.hom
    Nonempty (discRing x ≅ Γ(S.left, ⊤)) ∧
      ∃! i : affineDisc x ⟶ pullback (Over.mk (𝟙 B)).hom S.hom, IsDiscInclusion x i := by
  intro x
  obtain ⟨hI, hiso, -⟩ := point_of_base S
  have hpi : IsIso (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)) :=
    isIso_π_zero _ fun n m f ↦ by
      have := hiso _ _ f.unop
      change IsIso (Scheme.Γ.map ((graphsNeighbourhood x).map f.unop).op)
      infer_instance
  have hι : IsIso (graphsIdeal x ^ (0 + 1)).subschemeι := by
    rw [show graphsIdeal x ^ (0 + 1) = ⊥ by rw [pow_one]; exact hI]
    infer_instance
  have hsnd : IsIso (pullback.snd (Over.mk (𝟙 B)).hom S.hom) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 B) S.hom))
  have h0 : IsIso ((graphsIdeal x ^ (0 + 1)).subschemeι ≫
      pullback.snd (Over.mk (𝟙 B)).hom S.hom) := @IsIso.comp_isIso _ _ _ _ _ _ _ hι hsnd
  have haff : IsAffine ((graphsNeighbourhood x).obj 0) :=
    @IsAffine.of_isIso (graphsIdeal x ^ (0 + 1)).subscheme S.left _ h0 _
  have hto : IsIso (neighbourhoodToDisc x 0) :=
    @IsIso.comp_isIso _ _ _ _ _ ((graphsNeighbourhood x).obj 0).toSpecΓ _ inferInstance
      (Scheme.Spec.mapIso (@asIso _ _ _ _ (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ)
        (op 0)) hpi).op).isIso_hom
  refine ⟨⟨?_⟩, ?_⟩
  · exact (@asIso _ _ _ _ (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)) hpi) ≪≫
      Scheme.Γ.mapIso (@asIso _ _ _ _ _ h0).op.symm
  · refine ⟨@inv _ _ _ _ (neighbourhoodToDisc x 0) hto ≫ (graphsIdeal x ^ (0 + 1)).subschemeι,
      fun n ↦ ?_, fun i hi ↦ ?_⟩
    · have hmap := neighbourhoodToDisc_map x (homOfLE (Nat.zero_le n))
      have hιn : (graphsNeighbourhood x).map (homOfLE (Nat.zero_le n)) ≫
          (graphsIdeal x ^ (n + 1)).subschemeι = (graphsIdeal x ^ (0 + 1)).subschemeι :=
        Scheme.IdealSheafData.inclusion_subschemeι _
      have := hiso 0 n (homOfLE (Nat.zero_le n))
      refine (cancel_epi ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n)))).mp ?_
      rw [hιn, ← Category.assoc, hmap]
      exact @IsIso.hom_inv_id_assoc _ _ _ _ (neighbourhoodToDisc x 0) hto _ _
    · exact (@IsIso.eq_inv_comp _ _ _ _ _ (neighbourhoodToDisc x 0) hto _ _).mpr (hi 0)

/-- The rational point of the double point, as a tuple of one. -/
noncomputable abbrev doubleTuple : Unit → (DoublePoint.base ⟶ DoublePoint.doublePoint) :=
  fun _ ↦ DoublePoint.point

/-- Its ideal is that of the graph. -/
theorem graphsIdeal_doubleTuple : graphsIdeal doubleTuple = DoublePoint.graph.ker := by
  simp [graphsIdeal]
  rfl

/-- Its first infinitesimal neighbourhood is the whole double point. -/
theorem isIso_subschemeι_doubleTuple :
    IsIso (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι := by
  rw [graphsIdeal_doubleTuple, DoublePoint.ker_graph_sq]
  infer_instance

/-- The repeated point is counted twice: its graph taken twice is the whole double point, which
is not the graph. -/
theorem graphsIdeal_repeated :
    graphsIdeal (fun _ : Bool ↦ DoublePoint.point) = ⊥ ∧ graphsIdeal doubleTuple ≠ ⊥ := by
  refine ⟨?_, graphsIdeal_doubleTuple ▸ DoublePoint.ker_graph_ne_bot⟩
  rw [graphsIdeal, Fintype.prod_bool, ← sq]
  exact DoublePoint.ker_graph_sq

/-- The disc has more functions than the graph. -/
theorem not_injective_doubleTuple :
    ¬ Function.Injective
      (limit.π ((graphsNeighbourhood doubleTuple).op ⋙ Scheme.Γ) (op 0)).hom := by
  intro h
  let P := pullback DoublePoint.doublePoint.hom DoublePoint.base.hom
  let c : Cone ((graphsNeighbourhood doubleTuple).op ⋙ Scheme.Γ) :=
    { pt := Γ(P, ⊤)
      π :=
        { app := fun n ↦ (graphsIdeal doubleTuple ^ (n.unop + 1)).subschemeι.appTop
          naturality := fun n m f ↦ by
            change 𝟙 Γ(P, ⊤) ≫ _ = _ ≫ ((graphsNeighbourhood doubleTuple).map f.unop).appTop
            have e : (graphsNeighbourhood doubleTuple).map f.unop ≫
                (graphsIdeal doubleTuple ^ (n.unop + 1)).subschemeι =
              (graphsIdeal doubleTuple ^ (m.unop + 1)).subschemeι :=
              Scheme.IdealSheafData.inclusion_subschemeι _
            exact (Category.id_comp _).trans
              ((congrArg Scheme.Hom.appTop e).symm.trans (Scheme.Hom.comp_appTop _ _)) } }
  have := isIso_subschemeι_doubleTuple
  have hinj : Function.Injective
      (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι.appTop.hom :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs (IsIso (Scheme.Γ.map
        (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι.op)))).1
  refine DoublePoint.ker_graph_ne_bot (Scheme.IdealSheafData.ext_of_isAffine ?_)
  refine eq_bot_iff.2 fun a ha ↦ ?_
  have ha0 : (graphsIdeal doubleTuple ^ (0 + 1)).subschemeι.appTop a = 0 := by
    refine RingHom.mem_ker.1 ?_
    rw [show RingHom.ker (graphsIdeal doubleTuple ^ (0 + 1)).subschemeι.appTop.hom = _ from
      Scheme.IdealSheafData.ker_subschemeι_app _ ⟨⊤, isAffineOpen_top _⟩, zero_add, pow_one,
      graphsIdeal_doubleTuple]
    exact ha
  have hr : limit.lift _ c a = 0 := h <| by
    rw [map_zero, ← ConcreteCategory.comp_apply, limit.lift_π]
    exact ha0
  refine Ideal.mem_bot.2 (hinj ?_)
  rw [map_zero]
  change (c.π.app (op 1)) a = 0
  rw [← limit.lift_π c (op 1), ConcreteCategory.comp_apply, hr, map_zero]

/-- A map of the disc that factors through the graph is no inclusion. -/
theorem const_not_inclusion (c : affineDisc doubleTuple ⟶ DoublePoint.base.left) :
    ¬ IsDiscInclusion doubleTuple (c ≫ DoublePoint.graph) := by
  intro h
  have := isIso_subschemeι_doubleTuple
  have h1 : (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι ≫
      pullback.snd DoublePoint.doublePoint.hom DoublePoint.base.hom ≫ DoublePoint.graph =
        (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι := by
    conv_rhs => rw [← h 1, ← Category.assoc]
    rw [← Category.assoc]
    exact congrArg (· ≫ DoublePoint.graph) (DoublePoint.base_hom_ext _ _)
  have h2 : pullback.snd DoublePoint.doublePoint.hom DoublePoint.base.hom ≫ DoublePoint.graph =
      𝟙 _ := (cancel_epi (graphsIdeal doubleTuple ^ (1 + 1)).subschemeι).1
    (h1.trans (Category.comp_id _).symm)
  have : IsIso DoublePoint.graph := ⟨_, pullback.lift_snd _ _ _, h2⟩
  exact DoublePoint.ker_graph_ne_bot (Scheme.Hom.ker_eq_bot_of_isIso _)

/-- The restrictions of the functions on `X ×_B S` to the neighbourhoods, as functions on the
disc. -/
noncomputable def restrictToDisc (x : ι → (S ⟶ X)) :
    Γ(pullback X.hom S.hom, ⊤) ⟶ discRing x :=
  limit.lift ((graphsNeighbourhood x).op ⋙ Scheme.Γ)
    { pt := Γ(pullback X.hom S.hom, ⊤)
      π :=
        { app := fun n ↦ (graphsIdeal x ^ (n.unop + 1)).subschemeι.appTop
          naturality := fun n m f ↦ by
            change 𝟙 _ ≫ _ = _ ≫ ((graphsNeighbourhood x).map f.unop).appTop
            have e : (graphsNeighbourhood x).map f.unop ≫
                (graphsIdeal x ^ (n.unop + 1)).subschemeι =
              (graphsIdeal x ^ (m.unop + 1)).subschemeι :=
              Scheme.IdealSheafData.inclusion_subschemeι _
            exact (Category.id_comp _).trans
              ((congrArg Scheme.Hom.appTop e).symm.trans (Scheme.Hom.comp_appTop _ _)) } }

/-- The restriction to a neighbourhood of a function on `X ×_B S`. -/
theorem restrictToDisc_π (x : ι → (S ⟶ X)) (n : ℕ) :
    restrictToDisc x ≫ limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n) =
      (graphsIdeal x ^ (n + 1)).subschemeι.appTop :=
  limit.lift_π _ (op n)

/-- A cone over a tower whose legs are isomorphisms from some stage on is a limit. -/
theorem isIso_lift_of_isIso {C : Type*} [Category C] (F : ℕᵒᵖ ⥤ C) [HasLimit F] (c : Cone F)
    (n : ℕ) (h : ∀ m, n ≤ m → IsIso (c.π.app (op m))) : IsIso (limit.lift F c) := by
  have hn := h n le_rfl
  refine ⟨limit.π F (op n) ≫ inv (c.π.app (op n)), by simp, limit.hom_ext fun ⟨m⟩ ↦ ?_⟩
  rw [Category.assoc, Category.assoc, limit.lift_π, Category.id_comp]
  rcases le_total m n with hm | hm
  · rw [← c.w (homOfLE hm).op, IsIso.inv_hom_id_assoc]
    exact limit.w F (homOfLE hm).op
  · have := h m hm
    rw [← limit.w F (homOfLE hm).op, Category.assoc,
      ← (IsIso.inv_comp_eq _).2 (c.w (homOfLE hm).op).symm]
    simp

/-- If a power of the ideal of the graphs vanishes, the functions on the disc are those on
`X ×_B S`. -/
theorem isIso_restrictToDisc (x : ι → (S ⟶ X)) (n : ℕ) (h : graphsIdeal x ^ (n + 1) = ⊥) :
    IsIso (restrictToDisc x) := by
  refine isIso_lift_of_isIso _ _ n fun m hm ↦ ?_
  have h0 : graphsIdeal x ^ (m + 1) = ⊥ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show n + d + 1 = n + 1 + d by omega, pow_add, h, ← Scheme.IdealSheafData.zero_eq_bot,
      zero_mul]
  have : IsIso (graphsIdeal x ^ (m + 1)).subschemeι := by
    rw [h0]
    infer_instance
  exact inferInstanceAs (IsIso (Scheme.Γ.map (graphsIdeal x ^ (m + 1)).subschemeι.op))

/-- The disc around the rational point of the double point is the double point. -/
theorem affineDisc_doublePoint :
    Nonempty (affineDisc doubleTuple ≅ DoublePoint.doublePoint.left) := by
  have := isIso_restrictToDisc doubleTuple 1
    (by rw [graphsIdeal_doubleTuple]; exact DoublePoint.ker_graph_sq)
  exact ⟨Scheme.Spec.mapIso
    (DoublePoint.functionsIso.symm ≪≫ asIso (restrictToDisc doubleTuple)).op⟩

/-- The functions vanishing on the neighbourhoods of the graphs are a basis of the neighbourhoods
of zero. -/
theorem hasBasis_nhds_discAlgebra (x : ι → (S ⟶ X)) :
    (𝓝 (0 : (discAlgebra x).right)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      {r | (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)).hom r = 0} := by
  let F := (graphsNeighbourhood x).op ⋙ Scheme.Γ
  let f : (limit F : CommRingCat) →+* ∀ n, F.obj n := RingHom.pi fun n ↦ (limit.π F n).hom
  let _ (n : ℕᵒᵖ) : TopologicalSpace (F.obj n) := ⊥
  have (n : ℕᵒᵖ) : DiscreteTopology (F.obj n) := ⟨rfl⟩
  have h : 𝓝 (0 : (discAlgebra x).right) = ⨅ n : ℕ, Filter.principal
      {r : (limit F : CommRingCat) | (limit.π F (op n)).hom r = 0} := by
    refine (nhds_induced f 0).trans ?_
    rw [nhds_pi, Filter.pi, Filter.comap_iInf, ← op_surjective.iInf_comp]
    refine iInf_congr fun n ↦ ?_
    rw [Filter.comap_comap, nhds_discrete, map_zero, Pi.zero_apply, ← Filter.principal_singleton,
      Filter.comap_principal]
    rfl
  rw [h]
  refine Filter.hasBasis_iInf_principal (directed_of_isDirected_le fun m n hmn r hr ↦ ?_)
  exact (ConcreteCategory.congr_hom (limit.w F (homOfLE hmn).op) r).symm.trans
    ((congrArg (F.map (homOfLE hmn).op).hom hr).trans (map_zero _))

/-- The functions on the disc are complete for the ideal of those that vanish on the graphs. -/
theorem isAdicComplete_discRing [IsProper X.hom] [IsAffine S.left] (x : ι → (S ⟶ X)) :
    IsAdicComplete (discKer x 0) (discRing x) where
  haus' r hr := eq_zero_of_forall_mem_discKer x r fun n ↦ by
    simpa [discKer_eq_pow x n, SModEq.sub_mem] using hr (n + 1)
  prec' f hf := by
    have h : ∀ m, f m - f (m + 1) ∈ discKer x 0 ^ m := fun m ↦ by
      simpa [SModEq.sub_mem] using hf m.le_succ
    obtain ⟨C, hC⟩ := exists_sub_mem_discKer x (fun n ↦ f (n + 1)) fun n ↦ by
      rw [discKer_eq_pow, ← neg_sub, neg_mem_iff]
      exact h (n + 1)
    refine ⟨C, fun n ↦ ?_⟩
    have hn := Ideal.pow_le_pow_right n.le_succ (discKer_eq_pow x n ▸ hC n)
    simpa [SModEq.sub_mem] using sub_mem (h n) hn

/-- For a proper `X` and an affine test scheme the topology is that of the powers of the ideal of
the functions that vanish on the graphs, and the ring is complete for it. -/
theorem isAdic_discAlgebra [IsProper X.hom] [IsAffine S.left] (x : ι → (S ⟶ X)) :
    let I : Ideal (discAlgebra x).right :=
      RingHom.ker (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)).hom
    IsAdic I ∧ IsAdicComplete I (discAlgebra x).right := by
  intro I
  have hI : ∀ n, ((I ^ (n + 1) : Ideal (discAlgebra x).right) : Set (discAlgebra x).right) =
      {r | (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)).hom r = 0} := fun n ↦
    (congrArg (SetLike.coe : Ideal (discRing x) → Set (discRing x)) (discKer_eq_pow x n)).symm
  refine ⟨isAdic_iff.2 ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩, isAdicComplete_discRing x⟩
  · exact (I ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      (Filter.mem_of_superset ((hasBasis_nhds_discAlgebra x).mem_of_mem (i := n) trivial)
        ((hI n).ge.trans (Ideal.pow_le_pow_right n.le_succ)))
  · obtain ⟨n, -, hn⟩ := (hasBasis_nhds_discAlgebra x).mem_iff.1 hs
    exact ⟨n + 1, (hI n).le.trans hn⟩

/-- For a proper `X` and an affine test scheme the formal completion is ind-affine: the
neighbourhoods are affine, with quotients of the topological algebra as functions. -/
theorem isAffine_neighbourhood_discAlgebra [IsProper X.hom] [IsAffine S.left] (x : ι → (S ⟶ X))
    (n : ℕ) : IsAffine ((graphsNeighbourhood x).obj n) ∧
      Function.Surjective fun r : (discAlgebra x).right ↦
        (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)).hom r :=
  ⟨isAffine_neighbourhood x n, surjective_discRestrict x n⟩

section Line

open Polynomial

/-- The affine line over `ℚ`. -/
noncomputable abbrev line : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (C : ℚ →+* ℚ[X])))

/-- The rational point `a` of the line. -/
noncomputable abbrev linePoint (a : ℚ) : DoublePoint.base ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom a))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (evalRingHom a).comp C = RingHom.id ℚ from
        RingHom.ext fun c ↦ Polynomial.eval_C]
    exact Spec.map_id _)

instance : IsIso (pullback.fst line.hom DoublePoint.base.hom) :=
  inferInstanceAs (IsIso (pullback.fst line.hom (𝟙 (Spec (CommRingCat.of ℚ)))))

instance : IsAffine (pullback line.hom DoublePoint.base.hom) :=
  have : IsAffine line.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℚ[X])))
  .of_isIso (pullback.fst line.hom DoublePoint.base.hom)

/-- The polynomials are the functions on the line. -/
noncomputable def lineFunctions : ℚ[X] ≃+* Γ(pullback line.hom DoublePoint.base.hom, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).symm ≪≫ Scheme.Γ.mapIso
    (asIso (pullback.fst line.hom DoublePoint.base.hom)).op).commRingCatIsoToRingEquiv

/-- The origin of the line, as a tuple of one. -/
noncomputable abbrev lineOrigin : Unit → (DoublePoint.base ⟶ line) := fun _ ↦ linePoint 0

/-- The ideal of the graph of the point `a` is generated by `t - a`. -/
theorem ker_linePoint (a : ℚ) :
    (pullback.lift (linePoint a).left (𝟙 DoublePoint.base.left)
      ((Over.w (linePoint a)).trans (Category.id_comp _).symm) :
        DoublePoint.base.left ⟶ pullback line.hom DoublePoint.base.hom).ker.ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {lineFunctions (Polynomial.X - C a)} := by
  let σ : DoublePoint.base.left ⟶ pullback line.hom DoublePoint.base.hom :=
    pullback.lift (linePoint a).left (𝟙 DoublePoint.base.left)
      ((Over.w (linePoint a)).trans (Category.id_comp _).symm)
  have h : ((Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).inv ≫
      (pullback.fst line.hom DoublePoint.base.hom).appTop) ≫ σ.appTop =
      CommRingCat.ofHom (evalRingHom a) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (_ ≫ Scheme.Hom.appTop ·) (pullback.lift_fst _ _ _)
  have : IsAffine DoublePoint.base.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℚ)))
  rw [Scheme.Hom.ker_apply]
  ext b
  obtain ⟨f, rfl⟩ := lineFunctions.surjective b
  rw [Ideal.mem_span_singleton, map_dvd_iff, dvd_iff_isRoot]
  refine (congrArg (· = 0) (ConcreteCategory.congr_hom h f)).to_iff.trans ?_
  exact map_eq_zero_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).1

/-- The ideal of the points `a i` of the line is generated by the product of the `t - a i`. -/
theorem graphsIdeal_line (a : ι → ℚ) :
    (graphsIdeal fun i ↦ linePoint (a i)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {lineFunctions (∏ i, (Polynomial.X - C (a i)))} := by
  refine (ideal_prod _ _).trans ?_
  rw [map_prod, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ ker_linePoint (a i)

/-- The coordinate of the line is a function on the disc around the origin of which no power
vanishes, but the powers vanish on the neighbourhoods of the graph. -/
theorem exists_function_line : ∃ r : discRing lineOrigin, (∀ n : ℕ,
    (limit.π ((graphsNeighbourhood lineOrigin).op ⋙ Scheme.Γ) (op n)).hom (r ^ (n + 1)) = 0) ∧
      ¬ IsNilpotent r := by
  have hker (n : ℕ) (f : ℚ[X]) : (limit.π ((graphsNeighbourhood lineOrigin).op ⋙ Scheme.Γ)
      (op n)).hom ((restrictToDisc lineOrigin).hom (lineFunctions f)) = 0 ↔
        Polynomial.X ^ (n + 1) ∣ f := by
    have hI : (graphsIdeal lineOrigin).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {lineFunctions Polynomial.X} := by
      simpa using graphsIdeal_line fun _ : Unit ↦ 0
    have hk : RingHom.ker (graphsIdeal lineOrigin ^ (n + 1)).subschemeι.appTop.hom =
        Ideal.span {lineFunctions Polynomial.X ^ (n + 1)} := by
      refine (Scheme.IdealSheafData.ker_subschemeι_app _ ⟨⊤, isAffineOpen_top _⟩).trans
        ((congrFun (Scheme.IdealSheafData.ideal_pow _ _) _).trans ?_)
      rw [Pi.pow_apply, hI, Ideal.span_singleton_pow]
    refine (congrArg (· = 0) (ConcreteCategory.congr_hom (restrictToDisc_π lineOrigin n)
      (lineFunctions f))).to_iff.trans ((SetLike.ext_iff.1 hk _).trans ?_)
    rw [Ideal.mem_span_singleton, ← map_pow, map_dvd_iff]
  refine ⟨(restrictToDisc lineOrigin).hom (lineFunctions Polynomial.X), fun n ↦ ?_,
    fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [← map_pow, ← map_pow]
    exact (hker n _).2 dvd_rfl
  · rw [← map_pow, ← map_pow] at hm
    have := (pow_dvd_pow_iff X_ne_zero Polynomial.not_isUnit_X).1 ((hker m (Polynomial.X ^ m)).1
      ((congrArg _ hm).trans (map_zero _)))
    omega

/-- The ring of functions on the disc around the origin of the line is not discrete. -/
theorem not_discreteTopology_line : ¬ DiscreteTopology (discAlgebra lineOrigin).right := by
  intro _
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_discAlgebra lineOrigin).mem_iff.1
    (isOpen_discrete ({0} : Set (discAlgebra lineOrigin).right) |>.mem_nhds rfl)
  obtain ⟨r, hr, hnil⟩ := exists_function_line
  exact hnil ⟨n + 1, hn (hr n)⟩

end Line

/-- The functions on the disc depend only on the set of the points: a point that is counted twice in
the ideal has the same disc. -/
theorem discRing_eq_of_range [IsSeparated X.hom] (x : ι → (S ⟶ X)) (y : κ → (S ⟶ X))
    (hy : Function.Injective y) (h : Set.range x = Set.range y) :
    Nonempty (discRing x ≅ discRing y) := by
  have : IsAffineHom (𝟙 S : S ⟶ S).left := inferInstanceAs (IsAffineHom (𝟙 S.left))
  have e : (fun i ↦ 𝟙 S ≫ x i) = x := funext fun i ↦ Category.id_comp _
  obtain ⟨h', hi, -⟩ := LanglandsSpectral.exists_discMap_eq_comp (a := 𝟙 S) (x := x) (x' := y)
    (fun i ↦ by
      obtain ⟨j, hj⟩ := h.le ⟨i, rfl⟩
      exact ⟨j, (Category.id_comp _).trans hj.symm⟩)
    ⟨hy, fun j ↦ by
      obtain ⟨i, hi⟩ := h.ge ⟨j, rfl⟩
      exact ⟨i, (Category.id_comp _).trans hi⟩⟩
  exact ⟨eqToIso (congrArg discRing e.symm) ≪≫ asIso h'.discMap⟩

/-- The disc around two points whose graphs do not meet is the disjoint union of their discs. -/
theorem affineDisc_disjoint [IsProper X.hom] [IsAffine S.left] (p q : S ⟶ X)
    (h : Disjoint
      (Set.range (pullback.lift p.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))
      (Set.range (pullback.lift q.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))) :
    Nonempty (affineDisc (fun b : Bool ↦ cond b p q) ≅
      affineDisc (fun _ : Unit ↦ p) ⨿ affineDisc fun _ : Unit ↦ q) := by
  let y : ∀ _ : Bool, Unit → (S ⟶ X) := fun b _ ↦ cond b p q
  have hy : ∀ b, IsSubtuple (𝟙 S) (fun b : Bool ↦ cond b p q) (y b) := fun b ↦
    ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨b, Category.id_comp _⟩⟩
  have hpq : graphsIdeal (y true) ⊔ graphsIdeal (y false) = ⊤ := graphsIdeal_sup_eq_top h
  have hb := SatakeTheory.Factorisation.bijective_discSplit hy (by simp [graphsIdeal, y]) (by
    rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · rwa [sup_comm]
    · exact hpq
    · exact (hne rfl).elim)
  let f : discRing (fun b : Bool ↦ cond b p q) →+* discRing (y true) × discRing (y false) :=
    (hy true).discMap.hom.prod (hy false).discMap.hom
  have hf : Function.Bijective f :=
    ⟨fun r r' e ↦ hb.1 (funext fun b ↦ by
      cases b
      · exact congrArg Prod.snd e
      · exact congrArg Prod.fst e), fun c ↦ by
      obtain ⟨r, hr⟩ := hb.2 fun b ↦ Bool.rec c.2 c.1 b
      exact ⟨r, Prod.ext (congrFun hr true) (congrFun hr false)⟩⟩
  exact ⟨(Scheme.Spec.mapIso (RingEquiv.ofBijective f hf).toCommRingCatIso.op).symm ≪≫
    (asIso (coprodSpec (discRing (y true)) (discRing (y false)))).symm⟩

/-- There is at most one inclusion of the disc wherever the union of the graphs is affine, for any
`X` and any test scheme. -/
theorem isDiscInclusion_unique (x : ι → (S ⟶ X)) [IsAffine (graphsIdeal x).subscheme]
    {i j : affineDisc x ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i)
    (hj : IsDiscInclusion x j) : i = j :=
  have : ∀ n, IsAffine ((graphsNeighbourhood x).obj n) := (graphsIdeal x).isAffine_subscheme_pow
  hi.unique_of_isAffine hj

/-- The disc around one rational point over a field is local: its only closed point is the point. -/
theorem isLocalRing_disc {K : Type u} [Field K] {X : Over (Spec (CommRingCat.of K))}
    [IsSeparated X.hom] (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X) :
    IsLocalRing Γ(affineDisc fun _ : Unit ↦ p, ⊤) := by
  let x : Unit → (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X) := fun _ ↦ p
  let σ : Spec (CommRingCat.of K) ⟶ pullback X.hom (𝟙 (Spec (CommRingCat.of K))) :=
    pullback.lift p.left (𝟙 _) (Over.w p)
  have : IsClosedImmersion σ := isClosedImmersion_graph p
  have hI : graphsIdeal x = σ.ker := by
    simp [graphsIdeal, x, σ]
  have : IsLocalRing Γ((graphsNeighbourhood x).obj 0, ⊤) := by
    change IsLocalRing Γ((graphsIdeal x ^ (0 + 1)).subscheme, ⊤)
    rw [zero_add, pow_one, hI]
    exact (Scheme.Γ.mapIso (asIso σ.toImage).op ≪≫
      Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.isLocalRing
  have : IsLocalHom (discRestrict x 0) := ⟨fun r hr ↦ isUnit_of_isUnit_discRestrict hr⟩
  have : IsLocalRing (discRing x) := (discRestrict x 0).domain_isLocalRing
  exact (Scheme.ΓSpecIso (discRing x)).commRingCatIsoToRingEquiv.symm.isLocalRing

/-- If `X ×_B S` is affine, the disc has exactly one inclusion. -/
theorem existsUnique_isDiscInclusion_of_isAffine [IsAffine (pullback X.hom S.hom)]
    (x : ι → (S ⟶ X)) : ∃! i, IsDiscInclusion x i := by
  have : IsAffine (graphsIdeal x).subscheme :=
    isAffine_of_isAffineHom (graphsIdeal x).subschemeι
  let P := pullback X.hom S.hom
  have hi : IsDiscInclusion x (Spec.map (restrictToDisc x) ≫ P.isoSpec.inv) := fun n ↦ by
    let ιn := (graphsIdeal x ^ (n + 1)).subschemeι
    have h : ((neighbourhoodToDisc x n : _ ⟶ Spec (discRing x)) ≫ Spec.map (restrictToDisc x)) ≫
        P.isoSpec.inv = ιn := by
      refine (congrArg (· ≫ P.isoSpec.inv) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (restrictToDisc_π x n)))))).trans ?_
      exact (Iso.comp_inv_eq _).2 (Scheme.toSpecΓ_naturality ιn).symm
    exact (Category.assoc _ _ _).symm.trans h
  exact ⟨_, hi, fun j hj ↦ isDiscInclusion_unique x hj hi⟩

/-- The ideal of an effective Cartier divisor: near every point it is generated by a function that
is no zero divisor. -/
def IsCartier {Y : Scheme.{u}} (I : Y.IdealSheafData) : Prop :=
  ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
    ∃ f ∈ nonZeroDivisors Γ(Y, U.1), I.ideal U = Ideal.span {f}

/-- A subscheme that lifts to the whole of its inverse image is isomorphic to it. -/
theorem isIso_snd_of_isPullback {Y Z W : Scheme.{u}} {k : W ⟶ Z} {f : Z ⟶ Y} {j : W ⟶ Y}
    (h : IsPullback k (𝟙 W) f j) : IsIso (pullback.snd f j) := by
  rw [← h.isoPullback_inv_snd]
  infer_instance

/-- If the sum of the graphs is an effective Cartier divisor, so is its inverse image in the disc,
which the inclusion maps isomorphically to it. -/
theorem isCartier_preimage [IsProper X.hom] [IsAffine S.left] {x : ι → (S ⟶ X)}
    (h : IsCartier (graphsIdeal x)) {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) :
    IsCartier ((graphsIdeal x).comap i) ∧ IsIso (pullback.snd i (graphsIdeal x).subschemeι) := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · obtain ⟨V, hp, f, hf, hV⟩ := hi.exists_regular_equation (fun y ↦ by
      obtain ⟨W, hy, f, hf, hW⟩ := h y
      exact ⟨W, hy, f, (isRegular_iff_mem_nonZeroDivisors.2 hf).left.isSMulRegular, hW⟩) p
    exact ⟨V, hp, f, isRegular_iff_mem_nonZeroDivisors.1
      ((isLeftRegular_iff_isRegular).1 hf.isLeftRegular), hV⟩
  · have h0 := hi.isPullback_neighbourhoodToDisc 0
    have : IsIso (pullback.snd i (graphsIdeal x ^ (0 + 1)).subschemeι) := isIso_snd_of_isPullback h0
    rwa [zero_add, pow_one] at this

section Curve

open SatakeTheory.PointFibre
open scoped PowerSeries

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- For a smooth projective curve and an affine test scheme the disc has exactly one inclusion. -/
theorem existsUnique_isDiscInclusion {S : Over (Spec (CommRingCat.of k))} [IsAffine S.left]
    (x : ι → (S ⟶ X)) : ∃! i, IsDiscInclusion x i := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve x
  exact ⟨i, hi, fun j hj ↦ hj.unique hi⟩

variable (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (R : Type u) [CommRing R] [Algebra k R]

/-- A function on the target of a map to a spectrum, pulled back. -/
theorem inv_appTop_comp {A A' : CommRingCat.{u}} {Z : Scheme.{u}} (φ : A ⟶ A') (ν : Z ⟶ Spec A')
    {p : A' ⟶ Γ(Z, ⊤)} (h : ν.appTop = (Scheme.ΓSpecIso A').hom ≫ p) :
    (Scheme.ΓSpecIso A).inv ≫ (ν ≫ Spec.map φ).appTop = φ ≫ p := by
  rw [Scheme.Hom.comp_appTop, h, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id_assoc]

variable {x R} in
/-- The elements of the test ring as functions on the disc. -/
theorem discAlgebra_hom {I : Type u} [Fintype I]
    (y : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) (r : R) :
    (discAlgebra y).hom ((Scheme.ΓSpecIso (.of R)).inv r) = algebraMap R (discRing y) r := by
  refine Concrete.limit_ext ((graphsNeighbourhood y).op ⋙ Scheme.Γ) _ _ fun n ↦ ?_
  let i := discInclusion y
  let ν := neighbourhoodToDisc y n.unop
  let φ := CommRingCat.ofHom (discParamMap i)
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.Γ.mapCone (graphsProjection y).op).π.app n =
      φ ≫ limit.π ((graphsNeighbourhood y).op ⋙ Scheme.Γ) n := by
    have h1 : ν ≫ Spec.map φ = (graphsProjection y).ι.app n.unop := by
      refine (congrArg (ν ≫ ·) (SpecMap_discParamMap i)).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (· ≫ _) (isDiscInclusion_discInclusion y n.unop)
    exact (congrArg (_ ≫ Scheme.Hom.appTop ·) h1.symm).trans
      (inv_appTop_comp φ ν (appTop_neighbourhoodToDisc y n.unop))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h r)
  exact ConcreteCategory.congr_hom (limit.lift_π (Scheme.Γ.mapCone (graphsProjection y).op) n) _

/-- Around a rational point of a smooth projective curve that does not move, the functions are the
power series over the test ring, as a topological algebra, if the powers of the coordinate are the
neighbourhoods of zero. -/
theorem discAlgebra_constantPoint :
    let _ : WithIdeal R⟦X⟧ := ⟨Ideal.span {PowerSeries.X}⟩
    ∃ e : (discAlgebra fun _ : PUnit.{u + 1} ↦ constantPoint x R).right ≃+* R⟦X⟧,
      Continuous e ∧ Continuous e.symm ∧ ∀ r : R, e ((discAlgebra fun _ ↦ constantPoint x R).hom
        ((Scheme.ΓSpecIso (.of R)).inv r)) = PowerSeries.C r := by
  intro _
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  obtain ⟨e, hR, -, he⟩ := exists_discEquiv ht (R := R)
    (p := fun _ : PUnit.{u + 1} ↦ constantPoint x R) rfl
  let e' : (discAlgebra fun _ : PUnit.{u + 1} ↦ constantPoint x R).right ≃+* R⟦X⟧ := e.toRingEquiv
  have hI : ∀ n r, discRestrict (fun _ : PUnit.{u + 1} ↦ constantPoint x R) n r = 0 ↔
      e' r ∈ (WithIdeal.i ^ (n + 1) : Ideal R⟦X⟧) := fun n r ↦ by
    rw [← mem_discKer, discKer_eq_pow,
      ← Ideal.comap_map_of_bijective e.toAlgHom e.bijective (I := discKer _ 0 ^ (n + 1)),
      Ideal.mem_comap, Ideal.map_pow, he]
    rfl
  have hb := hasBasis_nhds_discAlgebra fun _ : PUnit.{u + 1} ↦ constantPoint x R
  have hJ := Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal R⟦X⟧)
  refine ⟨e', continuous_of_continuousAt_zero e' ?_, continuous_of_continuousAt_zero e'.symm ?_,
    fun r ↦ (congrArg e' (discAlgebra_hom _ r)).trans (hR r)⟩
  · rw [ContinuousAt, map_zero]
    exact (hb.tendsto_iff hJ).2 fun n _ ↦ ⟨n, trivial, fun r hr ↦
      Ideal.pow_le_pow_right n.le_succ ((hI n r).1 hr)⟩
  · rw [ContinuousAt, map_zero]
    exact (hJ.tendsto_iff hb).2 fun n _ ↦ ⟨n + 1, trivial, fun r hr ↦
      (hI n _).2 ((e'.apply_symm_apply r).symm ▸ hr)⟩

/-- So the ring of the disc is that of the power series, and the disc is its spectrum. -/
theorem affineDisc_constantPoint :
    Nonempty (discRing (fun _ : PUnit.{u + 1} ↦ constantPoint x R) ≃+* R⟦X⟧) ∧
      Nonempty (affineDisc (fun _ : PUnit.{u + 1} ↦ constantPoint x R) ≅ Spec (.of R⟦X⟧)) := by
  obtain ⟨e, -⟩ := discAlgebra_constantPoint x R
  let e' : discRing (fun _ : PUnit.{u + 1} ↦ constantPoint x R) ≃+* R⟦X⟧ := e
  exact ⟨⟨e'⟩, ⟨(Scheme.Spec.mapIso e'.toCommRingCatIso.op).symm⟩⟩

end Curve

end ClassicalLanglands.DiscAroundTupleSanity
