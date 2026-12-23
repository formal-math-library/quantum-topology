/-
Tests for the operads of manifolds with a structure on their basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.AlgebraicTopology.FactorizationHomology.Conical.Sanity
import Canon.Topology.Stratified.Conical.Families.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.StratifiedFactorization.BarredColours
import Canon.Lemmas.StratifiedFactorization.TruthValueHomology
import Canon.Lemmas.Topology.Conical.IsolatedPoints
import Canon.Lemmas.Checks.FactorizationHomology.BarredDisks
import Canon.Lemmas.Checks.FactorizationHomology.DiskGeneration
import Canon.Lemmas.Checks.FactorizationHomology.FamiliesOperad

/-!
# Tests for the operads of `B`-manifolds

* For every category of basics `Mfld(B)` and `Disk(B)` under disjoint union are symmetric
  monoidal ∞-categories, the inclusion being a symmetric monoidal functor, for all manifolds and
  for the second countable ones.  So is the ordinary category of disks, with its functor to
  `Disk(B)`.
* A family of `B`-manifolds is a family of singular manifolds with a structure on each member;
  with all basics allowed the families are those of singular manifolds, in every degree, and
  their barred versions those of the ordinary category.
* The families of one member are the `B`-manifolds and the morphisms of `Mfld(B)`, in every degree,
  for every category of basics, and those of `Disk(B)` its full subcategory on the disks.  So
  morphisms respect the structures: with two sheets over all basics none leads from the line in one
  sheet to the line in the other.
* The disks are the families all of whose members are disks: points, two points and the empty
  family are, a circle is not, with a point beside it or without; so are the families of the line
  with a point stratum, which is a singular basic.
* Any finite list of `B`-manifolds is exactly one family, whether they are second countable or
  not.  With a property of the manifolds the families are those whose members have it: for second
  countability uncountably many points are no member, while the families of disks stay the same.
* `Disk(B)` is the smallest full symmetric monoidal subcategory with the basics: a class of
  `B`-manifolds with the basics that is closed under disjoint union has all disks.
* The manifolds over a manifold, and the disks over it, are an ∞-operad.  Its families of one member
  are the objects of the slice over the manifold, barred or not, with the same morphisms; for the
  operads of disks they are those on disks.  Any finite list of objects of the slice is exactly one
  family over the manifold.
* Over the fold two points go disjointly into two points and never into one.  Over the point the
  point taken twice is an object, although no morphism over the fold leads from it to the point;
  a circle over itself is no disk, and nothing with a point in it lies over the empty manifold.
* Nonemptiness is an algebra with values in truth values under disjunction, so the constant
  functor at false is no factorization homology, absolute or relative.
* With truth values as target factorization homology exists for every category of basics, and
  over every manifold.  It restricts to the algebra, and is true exactly where a disk on which the
  algebra is true maps in.  A right adjoint of restriction would differ: having infinitely many
  isolated points is false on disks and true on the natural numbers.
* With the point as target factorization homology exists for all basics.  Without basics all
  manifolds are empty, and absolute and relative factorization homology exist for every target.
-/

noncomputable section

namespace BManifoldTensorSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open Topology.ConicalLevel InfinityCat BManifoldSanity SnglrFamSanity Topology.SnglrFam

/-! ### Vertices of families of objects -/

section Generic

variable {O M C E : SSet.{1}} (π : M ⟶ O) (mem : M ⟶ C) (f : E ⟶ C)

/-- Over the degenerate simplices of `b` the marked simplices are degenerate, in one way. -/
def IsDiscreteOver (b : O _⦋0⦌) : Prop :=
  ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : op ⦋0⦌ ⟶ k) (m : M.obj k), π.app k m = O.map θ b →
    ∃! v : {v : M _⦋0⦌ // π.app _ v = b}, M.map θ v.1 = m

variable {π mem f} {b : O _⦋0⦌}

/-- The family over `b` with given members. -/
def vertexOf (hd : IsDiscreteOver π b) (g : {v : M _⦋0⦌ // π.app _ v = b} → E _⦋0⦌)
    (hg : ∀ v, f.app _ (g v) = mem.app _ v.1) : (BManifold.alongMembers π mem f) _⦋0⦌ :=
  ⟨b, fun _ θ m h => E.map θ (g (hd θ m h).choose), fun k l θ η m h h' => by
      rw [← Functor.map_comp_apply E θ η]
      refine congrArg (fun v => E.map (θ ≫ η) (g v)) ?_
      refine ((hd _ _ h').choose_spec.2 _ ?_).symm
      exact (Functor.map_comp_apply M θ η _).trans (congrArg (M.map η) (hd θ m h).choose_spec.1),
    fun k θ m h => by
      rw [NatTrans.naturality_apply f θ, hg, ← NatTrans.naturality_apply mem θ,
        (hd θ m h).choose_spec.1]⟩

/-- The given members are its members. -/
theorem lift_vertexOf (hd : IsDiscreteOver π b) (g : {v : M _⦋0⦌ // π.app _ v = b} → E _⦋0⦌)
    (hg : ∀ v, f.app _ (g v) = mem.app _ v.1) (v : M _⦋0⦌)
    (h : π.app _ v = O.map (𝟙 _) (vertexOf hd g hg).base) :
    (vertexOf hd g hg).lift (𝟙 _) v h = g ⟨v, h.trans (Functor.map_id_apply O _ b)⟩ := by
  refine (Functor.map_id_apply E _ _).trans (congrArg g ?_)
  exact ((hd _ v h).choose_spec.2 _ (Functor.map_id_apply M _ v)).symm

/-- A family is given by the vertex of its base and its members. -/
theorem vertex_ext (hd : IsDiscreteOver π b) {x y : (BManifold.alongMembers π mem f) _⦋0⦌}
    (hx : x.base = b) (hy : y.base = b)
    (h : ∀ v h₁ h₂, x.lift (𝟙 _) v h₁ = y.lift (𝟙 _) v h₂) : x = y :=
  BManifold.Members.ext' (hx.trans hy.symm) fun k θ m e e' => by
    obtain ⟨⟨v, hv⟩, hm, -⟩ := hd θ m (e.trans (congrArg (O.map θ) hx))
    subst hm
    have e₁ : π.app _ v = O.map (𝟙 _) x.base := by rw [hv, hx, Functor.map_id_apply]
    have e₂ : π.app _ v = O.map (𝟙 _) y.base := by rw [hv, hy, Functor.map_id_apply]
    rw [x.lift_congr (Category.id_comp θ).symm _ e (by rwa [Category.id_comp]),
      y.lift_congr (Category.id_comp θ).symm _ e' (by rwa [Category.id_comp]),
      x.natural (𝟙 _) θ v e₁ _, y.natural (𝟙 _) θ v e₂ _, h v e₁ e₂]

/-- When the lifts are unique, the families of objects are those of the base, in every
degree. -/
theorem toBase_bijective (hf : ∀ k, Function.Bijective (f.app k)) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((BManifold.alongMembers.toBase π mem f).app n) := by
  refine ⟨fun x y h => BManifold.Members.ext' h fun k θ m e e' =>
    (hf k).1 ((x.over θ m e).trans (y.over θ m e').symm), fun s => ?_⟩
  refine ⟨⟨s, fun k θ m _ => ((hf k).2 (mem.app k m)).choose,
    fun k l θ η m _ _ => (hf l).1 ?_, fun k θ m _ => ((hf k).2 (mem.app k m)).choose_spec⟩, rfl⟩
  rw [((hf l).2 _).choose_spec, NatTrans.naturality_apply f η, ((hf k).2 _).choose_spec,
    NatTrans.naturality_apply mem η]

end Generic

theorem isDiscreteOver_famVertex (X : SnglrFam) :
    IsDiscreteOver snglrMarkedNerve.forget (famVertex X) := fun k θ m h => by
  obtain ⟨i, hi, huniq⟩ := existsUnique_ptVertex X θ m h
  refine ⟨⟨ptVertex X i, forget_ptVertex X i⟩, hi, ?_⟩
  rintro ⟨v, hv⟩ hm
  obtain ⟨j, rfl⟩ := exists_ptVertex X v hv
  exact Subtype.ext (congrArg (ptVertex X) (huniq j hm))

/-! ### `Mfld(B)` under disjoint union -/

variable {B : CategoryOfBasics}

/-- The family of some `B`-manifolds. -/
theorem exists_family (B : CategoryOfBasics) (X : SnglrFam)
    (M : ∀ i, {M : BManifold B //
      (BManifold.forget B).app _ M = snglrNerve.vertex (X.mem i)}) :
    ∃! x : (BManifold.mfldTensor B ⊤) _⦋0⦌, x.base = famVertex X ∧
      ∀ i h, (x.lift (𝟙 _) (ptVertex X i) h).1 = (M i).1 := by
  have hd := isDiscreteOver_famVertex X
  choose idx hidx using fun v : {v // snglrMarkedNerve.forget.app _ v = famVertex X} =>
    exists_ptVertex X v.1 v.2
  refine ⟨vertexOf (mem := snglrMarkedNerve.member) (f := BManifold.forgetOn B ⊤) hd
    (fun v => ⟨(M (idx v)).1, fun _ => trivial⟩) fun v => ?_, ⟨rfl, fun i h => ?_⟩, fun y hy => ?_⟩
  · exact (M (idx v)).2.trans ((member_ptVertex X _).symm.trans (congrArg _ (hidx v)))
  · refine (congrArg Subtype.val (lift_vertexOf hd _ _ _ h)).trans ?_
    exact congrArg (fun j => (M j).1) (ptVertex_injective X (hidx _))
  · refine vertex_ext hd hy.1 rfl fun v h₁ h₂ => Subtype.ext ?_
    have hv : snglrMarkedNerve.forget.app _ v = famVertex X := by
      rw [h₁, hy.1, Functor.map_id_apply]
    obtain ⟨i, rfl⟩ := exists_ptVertex X v hv
    rw [hy.2 i h₁]
    refine Eq.trans ?_ (congrArg Subtype.val (lift_vertexOf hd _ _ _ h₂)).symm
    exact (congrArg (fun j => (M j).1) (ptVertex_injective X (hidx ⟨_, hv⟩))).symm

/-- A family lies over the pointed set of its members. -/
theorem proj_eq_pt {X : SnglrFam} {x : (BManifold.mfldTensor B ⊤) _⦋0⦌}
    (h : x.base = famVertex X) : (BManifold.mfldTensor.proj B ⊤).app _ x = NFin.pt X.card := by
  change snglrTensorNerve.proj.app _ x.base = _
  rw [h]
  exact (CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor 0 _).trans
    (ComposableArrows.ext₀ rfl)

/-- The families of disks are those whose members are disks. -/
theorem mem_disk_iff {X : SnglrFam} {x : (BManifold.mfldTensor B ⊤) _⦋0⦌}
    (hx : x.base = famVertex X) :
    x ∈ (BManifold.Disk B ⊤).obj (op ⦋0⦌) ↔ ∀ i h,
      (x.lift (𝟙 _) (ptVertex X i) h).1 ∈ BManifold.IsDisk B := by
  rw [BManifold.Disk, vertex_mem_fullSubcomplex_iff]
  refine ⟨fun hm i h => hm _ h, fun hm v h => ?_⟩
  have hv : snglrMarkedNerve.forget.app _ v = famVertex X := by
    rw [h, hx, Functor.map_id_apply]
  obtain ⟨i, rfl⟩ := exists_ptVertex X v hv
  exact hm i h

/-- With all basics allowed, the families of `B`-manifolds are those of singular manifolds, in
every degree. -/
theorem mfldTensor_allBasics (n : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((BManifold.toFamilies allBasics).app n) :=
  toBase_bijective (BManifold.bijective_forgetOn_top forget_bijective) n

/-! ### Families of disks -/

/-- Being a disk depends only on the manifold. -/
theorem isDisk_congr {M N : BManifold allBasics} (h : M.space = N.space)
    (hN : N ∈ BManifold.IsDisk allBasics) : M ∈ BManifold.IsDisk allBasics := by
  unfold BManifold.IsDisk at hN ⊢
  rw [Set.mem_ofPred_eq] at hN ⊢
  rw [h]
  exact hN

theorem exists_famAll (X : SnglrFam) :
    ∃! x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌, x.base = famVertex X :=
  (mfldTensor_allBasics (op ⦋0⦌)).existsUnique _

/-- A family for all basics is one of disks exactly when its spaces are those of disks. -/
theorem mem_disk_allBasics {X : SnglrFam} {x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌}
    (hx : x.base = famVertex X) :
    x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) ↔ ∀ i, ∃ M ∈ BManifold.IsDisk allBasics,
      M.space = (X.mem i).space := by
  have hm : ∀ i h, BManifold.space (B := allBasics) (x.lift (𝟙 _) (ptVertex X i) h).1 =
      (X.mem i).space := fun i h =>
    (congrArg snglrNerve.space ((x.over _ _ h).trans (member_ptVertex X i))).trans
      (snglrNerve.space_vertex _)
  rw [mem_disk_iff hx]
  refine ⟨fun hd i => ?_, fun hd i h => ?_⟩
  · have h : snglrMarkedNerve.forget.app _ (ptVertex X i) =
        snglrTensorNerve.map (𝟙 _) x.base := by
      rw [forget_ptVertex, hx, Functor.map_id_apply]
    exact ⟨_, hd i h, hm i h⟩
  · obtain ⟨M, hM, hs⟩ := hd i
    exact isDisk_congr ((hm i h).trans hs.symm) hM

theorem pt_isDisk : ∃ M ∈ BManifold.IsDisk allBasics, M.space = pt.space :=
  let ⟨M, hM⟩ := exists_allBasics_space pt
  ⟨M, mem_disk_of_isBasic (show M.space.IsBasic by
    rw [hM]; obtain ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 0; exact ⟨φ, hφ, h⟩), hM⟩

/-- Families of points and of two points, and the empty family, are families of disks; a circle
is none, with a point beside it or without. -/
theorem disk_examples :
    (∀ x, x.base = famVertex pair → x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    (∀ x, x.base = famVertex (SnglrFam.single two) →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    (∀ x, x.base = famVertex ⟨0, Fin.elim0⟩ →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    (∀ x, x.base = famVertex ⟨2, ![pt, Conical.circle]⟩ →
      x ∉ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    ∀ x, x.base = famVertex (SnglrFam.single Conical.circle) →
      x ∉ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) := by
  obtain ⟨T, hT, hT', -⟩ := exists_disk_not_isBasic
  obtain ⟨C, hC, hC'⟩ := circle_not_mem_disk
  refine ⟨fun x hx => (mem_disk_allBasics hx).2 fun _ => pt_isDisk,
    fun x hx => (mem_disk_allBasics hx).2 fun _ => ⟨T, hT', hT⟩,
    fun x hx => (mem_disk_allBasics hx).2 fun i => i.elim0, fun x hx h => ?_, fun x hx h => ?_⟩
  · obtain ⟨M, hM, hs⟩ := (mem_disk_allBasics hx).1 h (1 : Fin 2)
    exact hC' (isDisk_congr (hC.trans hs.symm) hM)
  · obtain ⟨M, hM, hs⟩ := (mem_disk_allBasics hx).1 h (0 : Fin 1)
    exact hC' (isDisk_congr (hC.trans hs.symm) hM)

theorem line_isDisk :
    ∃ M ∈ BManifold.IsDisk allBasics, M.space = Conical.euclidean 1 :=
  let ⟨M, hM⟩ := exists_allBasics_space (Conical.euclidean 1 : SnglrInfty)
  ⟨M, mem_disk_of_isBasic (show M.space.IsBasic by
    rw [hM]; obtain ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 1; exact ⟨φ, hφ, h⟩), hM⟩

/-- A family of basics is one of disks, as are the line and the family of the line and two
points; infinitely many points are none. -/
theorem disk_basics_line_naturals :
    (∀ (X : SnglrFam) x, x.base = famVertex X → (∀ i, (X.mem i).space.IsBasic) →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    (∀ x, x.base = famVertex SnglrFamSanity.line → x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    (∀ x, x.base = famVertex ⟨2, ![(Conical.euclidean 1 : SnglrInfty), two]⟩ →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    ∀ x, x.base = famVertex (SnglrFam.single Conical.naturals) →
      x ∉ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) := by
  refine ⟨fun X x hx h => (mem_disk_allBasics hx).2 fun i => ?_,
    fun x hx => (mem_disk_allBasics hx).2 fun _ => line_isDisk,
    fun x hx => (mem_disk_allBasics hx).2 fun i => ?_, fun x hx h => ?_⟩
  · obtain ⟨M, hM⟩ := exists_allBasics_space (X.mem i)
    exact ⟨M, mem_disk_of_isBasic (show M.space.IsBasic by rw [hM]; exact h i), hM⟩
  · obtain ⟨T, hT, hT', -⟩ := exists_disk_not_isBasic
    fin_cases i
    exacts [line_isDisk, ⟨T, hT', hT⟩]
  · obtain ⟨M, hM, hs⟩ := (mem_disk_allBasics hx).1 h (0 : Fin 1)
    obtain ⟨ι, hι, U, f, hU, -, hcov⟩ := by
      unfold BManifold.IsDisk at hM
      rw [Set.mem_ofPred_eq, hs] at hM
      exact hM
    let D := (Snglr.of ((SnglrFam.single Conical.naturals).mem (0 : Fin 1)).space).toSpace.carrier
    have hD : DiscreteTopology D := inferInstanceAs (DiscreteTopology ℕ)
    have hfin : (⋃ j, Set.range (f j).1 : Set ℕ).Finite := Set.finite_iUnion fun j =>
      (@Conical.range_subsingleton_of_isBasic _ (hU j) D _ hD _ (f j).2.1.2.1.continuous).finite
    exact Set.infinite_univ (hcov ▸ hfin)

/-- A singular basic is a disk: the line with a point stratum, alone or beside a point, makes a
family of disks, and a family of it exists.  So the basics of `Disk(B)` are not only the smooth
ones. -/
theorem disk_singular_basic :
    (¬ (Set.range (Conical.coneFiniteSet Bool).toStratifiedSpace.strat).Subsingleton) ∧
    (∃ x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌,
      x.base = famVertex (SnglrFam.single (Conical.coneFiniteSet Bool : SnglrInfty))) ∧
    (∀ x, x.base = famVertex (SnglrFam.single (Conical.coneFiniteSet Bool : SnglrInfty)) →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
    ∀ x, x.base = famVertex ⟨2, ![(Conical.coneFiniteSet Bool : SnglrInfty), pt]⟩ →
      x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) := by
  have hcone : ∃ M ∈ BManifold.IsDisk allBasics, M.space = Conical.coneFiniteSet Bool :=
    let ⟨M, hM⟩ := exists_allBasics_space (Conical.coneFiniteSet Bool : SnglrInfty)
    ⟨M, mem_disk_of_isBasic (show M.space.IsBasic by
      rw [hM]
      obtain ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet Bool
      exact ⟨φ, hφ, h⟩), hM⟩
  refine ⟨fun h => ?_, (exists_famAll _).exists,
    fun x hx => (mem_disk_allBasics hx).2 fun _ => hcone,
    fun x hx => (mem_disk_allBasics hx).2 fun i => ?_⟩
  · have h' := h ⟨(OpenCone.apex : OpenCone Bool), rfl⟩ ⟨OpenCone.mk 1 true, rfl⟩
    change WithUpper.toUpper _ = (if (1 : NNReal) = 0 then _ else _) at h'
    rw [if_neg one_ne_zero] at h'
    simp at h'
  · fin_cases i
    exacts [hcone, pt_isDisk]

/-- Every finite list of `B`-manifolds is exactly one family, and it is a family of disks if and
only if they are disks. -/
theorem existsUnique_family (B : CategoryOfBasics) (n : ℕ) (M : Fin n → BManifold B) :
    ∃! x : (BManifold.mfldTensor B ⊤) _⦋0⦌,
      x.base = famVertex ⟨n, fun i => (M i).space⟩ ∧
        (∀ i h, (x.lift (𝟙 _) (ptVertex ⟨n, fun i => (M i).space⟩ i) h).1 = M i) ∧
          (x ∈ (BManifold.Disk B ⊤).obj (op ⦋0⦌) ↔ ∀ i, M i ∈ BManifold.IsDisk B) := by
  obtain ⟨x, ⟨hx, hl⟩, hu⟩ := exists_family B ⟨n, fun i => (M i).space⟩ fun i =>
    ⟨M i, (snglrNerve.vertex_space _).symm⟩
  refine ⟨x, ⟨hx, hl, (mem_disk_iff hx).trans ⟨fun h i => ?_, fun h i hi => (hl i hi).symm ▸ h i⟩⟩,
    fun y hy => hu y ⟨hy.1, hy.2.1⟩⟩
  have hi := (forget_ptVertex ⟨n, fun i => (M i).space⟩ i).trans
    (hx.symm.trans (Functor.map_id_apply snglrTensorNerve _ _).symm)
  exact (congrArg (· ∈ BManifold.IsDisk B) (hl i hi)).mp (h i hi)

section Property

open BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)

/-- Families of `B`-manifolds with a property are families of `B`-manifolds. -/
def allFamilies : mfldTensor B P ⟶ mfldTensor B ⊤ where
  app _ := TypeCat.ofHom fun x => ⟨x.base, fun _ θ m h => ⟨(x.lift θ m h).1, fun _ => trivial⟩,
    fun _ _ θ η m h h' => Subtype.ext (congrArg Subtype.val (x.natural θ η m h h') :), x.over⟩
  naturality _ _ _ := rfl

variable {B P}

theorem allFamilies_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((allFamilies B P).app n) := fun x y hxy =>
  Members.ext' (congrArg Members.base hxy :) fun k θ m h h' => Subtype.ext <| by
    have key : ∀ z : Members snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤) n,
        z = (allFamilies B P).app n y → ∀ hz, (z.lift θ m hz).1 = (y.lift θ m h').1 := by
      rintro _ rfl hz
      rfl
    exact key _ hxy h

/-- The lift of a member of a vertex lies on that member. -/
theorem exists_space_lift {n : SimplexCategoryᵒᵖ} (x : (mfldTensor B P).obj n) (a)
    (i : Fin (x.base.obj a).card) :
    ∃ h, BManifold.space (B := B) (x.lift (SimplexCategory.const ⦋0⦌ n.unop a.as.down).op
      (ptVertex (x.base.obj a) i) h).1 = ((x.base.obj a).mem i).space :=
  ⟨(forget_ptVertex _ _).trans (eq_ofNerve_mk₀
      (snglrTensorNerve.map (SimplexCategory.const ⦋0⦌ n.unop a.as.down).op x.base)).symm,
    (congrArg snglrNerve.space ((x.over _ _ _).trans (member_ptVertex _ i))).trans
      (snglrNerve.space_vertex _)⟩

/-- A simplex of families is one of manifolds with the property when the members of its vertices
have it. -/
theorem mem_range_allFamilies_iff {n : SimplexCategoryᵒᵖ} (x : (mfldTensor B ⊤).obj n) :
    x ∈ Set.range ((allFamilies B P).app n) ↔
      ∀ a i, P ((x.base.obj a).mem i).space.carrier := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩ a i
    obtain ⟨h, hs⟩ := exists_space_lift y a i
    exact (congrArg (fun X => P (ConicallySmoothStratifiedSpace.carrier X)) hs).mp
      ((vertex_mem_fullSubcomplex_iff _).1 (y.lift _ _ h).2)
  · refine ⟨⟨x.base, fun k θ m h => ⟨(x.lift θ m h).1, fun v => ?_⟩, fun k l θ η m h h' =>
      Subtype.ext (congrArg Subtype.val (x.natural θ η m h h') :), x.over⟩, rfl⟩
    change P (snglrNerve.space ((forget B).app _ ((mfld B).map v.op (x.lift θ m h).1))).carrier
    rw [NatTrans.naturality_apply (forget B), show (forget B).app k (x.lift θ m h).1 = _ from
      x.over θ m h]
    have key : ∀ F : SnglrFam, (∃ a, F = x.base.obj a) → ∀ i, P (F.mem i).space.carrier := by
      rintro _ ⟨a, rfl⟩
      exact hx a
    exact key _ ⟨_, congrArg (fun S : snglrTensorNerve.obj k =>
      S.obj ⟨v.toOrderHom.uliftMap.{0, 0, 0, 0} ⟨0⟩⟩) h⟩ (m.obj _).2

/-- The families of disks are the same for all properties that disks have. -/
theorem exists_disk_iso [IsManifoldProperty P] :
    ∃ (f : mfldTensor B P ⟶ mfldTensor B ⊤) (e : (Disk B P : SSet.{1}) ≅ (Disk B ⊤ : SSet.{1})),
      f ≫ mfldTensor.proj B ⊤ = mfldTensor.proj B P ∧ e.hom ≫ (Disk B ⊤).ι = (Disk B P).ι ≫ f := by
  let f : (Disk B P : SSet.{1}) ⟶ (Disk B ⊤ : SSet.{1}) :=
    Subcomplex.lift ((Disk B P).ι ≫ allFamilies B P) (by
      rintro n _ ⟨y, rfl⟩
      exact y.2)
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨fun x y h => Subtype.ext
      (allFamilies_injective n (congrArg Subtype.val h)), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := (mem_range_allFamilies_iff (P := P) x).2 fun a i => by
      obtain ⟨h, hs⟩ := exists_space_lift x a i
      refine (congrArg (fun X => P (ConicallySmoothStratifiedSpace.carrier X)) hs).mp
        (property_of_mem_isDisk ?_)
      have h' := hx (SimplexCategory.const ⦋0⦌ n.unop a.as.down) _
        (h.trans (Functor.map_id_apply snglrTensorNerve _ _).symm)
      exact (congrArg (fun z => z.1 ∈ IsDisk B) (x.lift_congr (Category.comp_id _) _ _ h)).mp h'
    exact ⟨⟨y, hx⟩, rfl⟩
  exact ⟨allFamilies B P, asIso f, rfl, rfl⟩

end Property

/-- The families of the `B`-manifolds with a property, such as second countability, are those among
all families whose members have it. -/
theorem exists_property_inclusion (B : CategoryOfBasics)
    (P : ∀ (X : Type) [TopologicalSpace X], Prop) :
    ∃ f : BManifold.mfldTensor B P ⟶ BManifold.mfldTensor B ⊤,
      f ≫ BManifold.mfldTensor.proj B ⊤ = BManifold.mfldTensor.proj B P ∧
      (∀ n, Function.Injective (f.app n)) ∧
      ∀ n x, x ∈ Set.range (f.app n) ↔ ∀ a i, P ((x.base.obj a).mem i).space.carrier :=
  ⟨allFamilies B P, rfl, allFamilies_injective, fun _ => mem_range_allFamilies_iff⟩

/-- An uncountable discrete manifold is a member of a family, but of no family of second countable
manifolds; it is no disk. -/
theorem exists_member_not_secondCountable :
    ∃ M : SnglrInfty, (∃ x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌,
        x.base = famVertex (SnglrFam.single M) ∧ x ∉ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) ∧
      ¬ ∃ x : (BManifold.mfldTensor allBasics) _⦋0⦌, x.base = famVertex (SnglrFam.single M) := by
  obtain ⟨Y, hY⟩ := FurtherTheory.exists_singularManifold_not_secondCountable
  obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single Y)
  refine ⟨Y, ⟨x, hx, fun h => ?_⟩, fun ⟨z, hz⟩ => hY ?_⟩
  · obtain ⟨M, hM, hs⟩ := (mem_disk_allBasics hx).1 h (0 : Fin 1)
    have := FurtherTheory.StratifiedCountability.secondCountableTopology_of_isDisk hM
    rw [hs] at this
    exact hY this
  · have h := (mem_range_allFamilies_iff _).1 ⟨z, rfl⟩ ⟨⟨0⟩⟩
    change ∀ i, SecondCountableTopology ((z.base.obj ⟨⟨0⟩⟩).mem i).space.carrier at h
    rw [hz] at h
    exact h (0 : Fin 1)

/-- By default the line, which is uncountable, is a member of a family. -/
theorem exists_family_line :
    ∃ x : (BManifold.mfldTensor allBasics) _⦋0⦌,
      x.base = famVertex (SnglrFam.single (Conical.euclidean 1)) := by
  obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single (Conical.euclidean 1))
  obtain ⟨z, rfl⟩ := (mem_range_allFamilies_iff (P := @SecondCountableTopology) x).2 (by
    rw [hx]
    exact fun _ _ => inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin 1))))
  exact ⟨z, hx⟩

/-- The manifolds of `Mfld(B)` are by default second countable. -/
theorem secondCountable_of_mem_underlying (B : CategoryOfBasics) :
    ∀ x ∈ (underlying (BManifold.mfldTensor.proj B)).obj (op ⦋0⦌), ∀ i,
      SecondCountableTopology ((x.base.obj ⟨⟨0⟩⟩).mem i).space.carrier :=
  fun x _ => (mem_range_allFamilies_iff _).1 ⟨x, rfl⟩ ⟨⟨0⟩⟩

/-- The inclusion is that of a full subcategory: a simplex is in its range once its vertices
are. -/
theorem range_inclusion_full (B : CategoryOfBasics) (n : SimplexCategoryᵒᵖ)
    (x : (BManifold.mfldTensor B ⊤).obj n) :
    x ∈ Set.range ((BManifold.Disk.inclusion B ⊤).hom.left.app n) ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, (BManifold.mfldTensor B ⊤).map v.op x ∈
        Set.range ((BManifold.Disk.inclusion B ⊤).hom.left.app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨y, rfl⟩ v
    exact ⟨(BManifold.Disk B ⊤ : SSet.{1}).map v.op y, rfl⟩
  · intro h
    refine ⟨⟨x, fun v => ?_⟩, rfl⟩
    obtain ⟨z, hz⟩ := h v
    exact hz ▸ (vertex_mem_fullSubcomplex_iff _).1 z.2

/-- In `Mfld(B)` the image of `Disk(B)` has the family of two points and not that of the
circle. -/
theorem range_inclusion :
    (∀ x, x.base = famVertex (SnglrFam.single two) →
      x ∈ Set.range ((BManifold.Disk.inclusion allBasics ⊤).hom.left.app (op ⦋0⦌))) ∧
    ∀ x, x.base = famVertex (SnglrFam.single Conical.circle) →
      x ∉ Set.range ((BManifold.Disk.inclusion allBasics ⊤).hom.left.app (op ⦋0⦌)) := by
  refine ⟨fun x hx => ⟨⟨x, disk_examples.2.1 x hx⟩, rfl⟩, fun x hx => ?_⟩
  rintro ⟨y, rfl⟩
  exact disk_examples.2.2.2.2 _ hx y.2

/-- The families of `B`-manifolds with all basics, and their edges: two points map over the fold
to two points and not to one. -/
theorem mfldTensor_edges_over_fold (x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌)
    (hx : x.base = famVertex pair) :
    (∃ e, (BManifold.mfldTensor allBasics ⊤).δ 1 e = x ∧
      (BManifold.mfldTensor.proj allBasics ⊤).app _ e = foldPair) ∧
    ¬ ∃ e, (BManifold.mfldTensor allBasics ⊤).δ 1 e = x ∧
      ((BManifold.mfldTensor allBasics ⊤).δ 0 e).base = famVertex (SnglrFam.single pt) ∧
      (BManifold.mfldTensor.proj allBasics ⊤).app _ e = foldPair := by
  let b := BManifold.toFamilies allBasics
  obtain ⟨⟨e₀, h₁, -, hp⟩, hno⟩ := edges_over_fold
  refine ⟨?_, ?_⟩
  · obtain ⟨e, rfl⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 e₀
    refine ⟨e, (mfldTensor_allBasics (op ⦋0⦌)).1 ?_, hp⟩
    exact ((SSet.δ_naturality_apply b 1 e).trans h₁).trans hx.symm
  · rintro ⟨e, h₁, h₀, hp⟩
    refine hno ⟨b.app _ e, ?_, ?_, hp⟩
    · exact (SSet.δ_naturality_apply b 1 e).symm.trans ((congrArg (b.app _) h₁).trans hx)
    · exact (SSet.δ_naturality_apply b 0 e).symm.trans h₀

/-- Disjoint union is the tensor product: over the fold a coCartesian edge leads from two points to
the space of two points, and from the empty family one leads to the empty manifold, the unit. -/
theorem exists_isCoCartesianEdge_union :
    (∃ e, IsCoCartesianEdge (BManifold.mfldTensor.proj allBasics ⊤) e ∧
      (BManifold.mfldTensor.proj allBasics ⊤).app _ e = foldPair ∧
      ((BManifold.mfldTensor allBasics ⊤).δ 1 e).base = famVertex pair ∧
      ((BManifold.mfldTensor allBasics ⊤).δ 0 e).base = famVertex (SnglrFam.single two)) ∧
    ∀ M : SnglrInfty, IsEmpty M.space.carrier →
      ∃ e, IsCoCartesianEdge (BManifold.mfldTensor.proj allBasics ⊤) e ∧
        ((BManifold.mfldTensor allBasics ⊤).δ 1 e).base = famVertex noFam ∧
        ((BManifold.mfldTensor allBasics ⊤).δ 0 e).base = famVertex (SnglrFam.single M) := by
  let b := BManifold.toFamilies allBasics
  have key {X Y : SnglrFam} (g : X ⟶ Y) (hg : IsExhaustive g) :
      ∃ e, IsCoCartesianEdge (BManifold.mfldTensor.proj allBasics ⊤) e ∧ b.app _ e = famEdge g ∧
        ((BManifold.mfldTensor allBasics ⊤).δ 1 e).base = famVertex X ∧
        ((BManifold.mfldTensor allBasics ⊤).δ 0 e).base = famVertex Y := by
    obtain ⟨e, he⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 (famEdge g)
    refine ⟨e, BManifold.isCoCartesianEdge_of_isExhaustive e ?_, he,
      (SSet.δ_naturality_apply b 1 e).symm.trans ((congrArg _ he).trans (δ_famEdge g).1),
      (SSet.δ_naturality_apply b 0 e).symm.trans ((congrArg _ he).trans (δ_famEdge g).2)⟩
    rw [show e.base = famEdge g from he]
    exact (BManifold.edgeHom_ofNerve g).symm ▸ hg
  refine ⟨?_, fun M hM => ?_⟩
  · obtain ⟨e, he, hb, h₁, h₀⟩ := key pairToTwo fun ⟨j, y⟩ => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨i, hi⟩ := (by decide : ∀ y : Bool, ∃ i : Fin 2, decide (i.1 = 1) = y) y
      exact ⟨⟨i, (0 : EuclideanSpace ℝ (Fin 0))⟩, rfl, hi⟩
    exact ⟨e, he, (congrArg (snglrTensorNerve.proj.app _) hb).trans (proj_famEdge pairToTwo),
      h₁, h₀⟩
  · obtain ⟨e, he, -, h₁, h₀⟩ := key (X := noFam) (Y := SnglrFam.single M)
      ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩ fun q => hM.elim q.2
    exact ⟨e, he, h₁, h₀⟩

/-- With all basics allowed a simplex of `Mfld(B)` under disjoint union is the same as one of
the families of singular manifolds: the one below it. -/
theorem mfldTensor_bijective_base (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : (BManifold.mfldTensor allBasics ⊤).obj n => x.base :=
  mfldTensor_allBasics n

/-- The empty manifold is the unit of `Mfld(B)` under disjoint union: for every `B` there is one
object over the pointed set of no elements, and with all basics allowed exactly one edge leads
from it to the family of a given manifold, so it is also initial. -/
theorem mfldTensor_unit (B : CategoryOfBasics) :
    (∃! x : (BManifold.mfldTensor B ⊤) _⦋0⦌, x.base = famVertex noFam ∧
      (BManifold.mfldTensor.proj B ⊤).app _ x = NFin.pt 0) ∧
    ∀ (M : SnglrInfty) (x y : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌),
      x.base = famVertex noFam → y.base = famVertex (SnglrFam.single M) →
        ∃! e, (BManifold.mfldTensor allBasics ⊤).δ 1 e = x ∧
          (BManifold.mfldTensor allBasics ⊤).δ 0 e = y := by
  refine ⟨?_, fun M x y hx hy => ?_⟩
  · obtain ⟨x, ⟨hx, -⟩, hu⟩ := exists_family B noFam fun i => Fin.elim0 i
    exact ⟨x, ⟨hx, proj_eq_pt hx⟩, fun y hy => hu y ⟨hy.1, fun i => Fin.elim0 i⟩⟩
  · let b := BManifold.toFamilies allBasics
    have hb : ∀ (i : Fin 2) e, (b.app _ ((BManifold.mfldTensor allBasics ⊤).δ i e)) =
        snglrTensorNerve.δ i (b.app _ e) := fun i e => (SSet.δ_naturality_apply b i e).symm
    obtain ⟨e₀, ⟨h₁, h₀⟩, hu⟩ := edge_from_empty M
    obtain ⟨e, rfl⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 e₀
    refine ⟨e, ⟨(mfldTensor_allBasics (op ⦋0⦌)).1 ((hb 1 e).trans (h₁.trans hx.symm)),
      (mfldTensor_allBasics (op ⦋0⦌)).1 ((hb 0 e).trans (h₀.trans hy.symm))⟩, fun e' he' => ?_⟩
    exact (mfldTensor_allBasics (op ⦋1⦌)).1 (hu _
      ⟨(hb 1 e').symm.trans ((congrArg (b.app _) he'.1).trans hx),
        (hb 0 e').symm.trans ((congrArg (b.app _) he'.2).trans hy)⟩)

/-- The families of one member are the `B`-manifolds, with the same morphisms in every degree:
`Mfld(B)` is the underlying ∞-category of `Mfld(B)` under disjoint union. -/
theorem exists_iso_underlying (B : CategoryOfBasics)
    (P : ∀ (X : Type) [TopologicalSpace X], Prop) :
    ∃ m : (underlying (BManifold.mfldTensor.proj B P) : SSet.{1}) ≅
        (InfinityCat.fullSubcomplex (BManifold.mfld B)
          {M | P (BManifold.space (B := B) M).carrier} : SSet.{1}),
      ∀ n x, x.1.base = singleApp ((BManifold.forget B).app n (m.hom.app n x).1) := by
  let m := BManifold.theMember (BManifold.forgetOn B P)
  have : IsIso m := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun n => (isIso_iff_bijective _).2 ⟨BManifold.theMember_injective _ n,
      fun e => BManifold.exists_theMember_eq _ e⟩
  refine ⟨@asIso _ _ _ _ m this, fun n x => ?_⟩
  refine (singleApp_member_markAt _ (BManifold.isOverPt_base _ x.2)).symm.trans ?_
  exact congrArg singleApp (BManifold.theMember_comp (BManifold.forgetOn B P) x).symm

/-- The two ∞-categories of the arrow `Disk(B) ⊂ Mfld(B)`: over the pointed set with one element its
target has all `B`-manifolds, its source is the full subcategory on the disks, and the arrow is the
inclusion. -/
theorem exists_iso_inclusion (B : CategoryOfBasics) :
    ∃ (d : (underlying (BManifold.Disk.inclusion B).left.hom : SSet.{1}) ≅
          (InfinityCat.fullSubcomplex (BManifold.mfld B) (BManifold.IsDisk B) : SSet.{1}))
        (m : (underlying (BManifold.Disk.inclusion B).right.hom : SSet.{1}) ≅ BManifold.mfld B),
      d.hom ≫ Subcomplex.ι _ =
        Subcomplex.fromPreimage (underlying (BManifold.Disk.inclusion B).right.hom)
          (BManifold.Disk.inclusion B).hom.left ≫ m.hom := by
  let i : BManifold.mfldOn B ⊤ ⟶ BManifold.mfld B := Subcomplex.ι _
  have : IsIso i := (NatTrans.isIso_iff_isIso_app _).2 fun n =>
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => trivial⟩, rfl⟩⟩
  let e : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) ⟶ BManifold.mfld B :=
    BManifold.theMember (BManifold.forgetOn B ⊤) ≫ i
  have : IsIso e := IsIso.comp_isIso' (BManifold.isIso_theMember _) inferInstance
  exact ⟨BManifold.underlyingFullIso e BManifold.mem_diskFamilies_iff_theMember,
    @asIso _ _ _ _ e this, rfl⟩

/-- With two sheets over all basics no morphism over the identity leads from the family of the line
in one sheet to that of the line in the other: morphisms respect the structures. -/
theorem exists_no_edge_twoSheets :
    ∃ x y : (BManifold.mfldTensor twoSheets ⊤) _⦋0⦌,
      x.base = famVertex (SnglrFam.single line.toSnglr) ∧
      y.base = famVertex (SnglrFam.single line.toSnglr) ∧
      ∀ e ∈ (underlying (BManifold.mfldTensor.proj twoSheets ⊤)).obj (op ⦋1⦌),
        (BManifold.mfldTensor twoSheets ⊤).δ 1 e = x →
          (BManifold.mfldTensor twoSheets ⊤).δ 0 e ≠ y := by
  obtain ⟨m, hm⟩ := exists_iso_underlying twoSheets ⊤
  obtain ⟨x, y, hx, hy, h⟩ := exists_no_edge
  let M (z : (BManifold.mfld twoSheets) _⦋0⦌) := m.inv.app (op ⦋0⦌) ⟨z, fun _ => trivial⟩
  have hM : ∀ z, (m.hom.app _ (M z)).1 = z := fun z => congrArg Subtype.val
    (ConcreteCategory.congr_hom (congr_app m.inv_hom_id _) ⟨z, fun _ => trivial⟩)
  have hb : ∀ z, (BManifold.forget twoSheets).app (op ⦋0⦌) z = snglrNerve.vertex line.toSnglr →
      (M z).1.base = famVertex (SnglrFam.single line.toSnglr) := fun z hz => by
    rw [hm, hM, hz]
    exact eq_ofNerve_mk₀ _
  have hδ : ∀ (i : Fin 2) (e : (underlying (BManifold.mfldTensor.proj twoSheets ⊤)).obj (op ⦋1⦌)) z,
      (BManifold.mfldTensor twoSheets ⊤).δ i e.1 = (M z).1 →
        (BManifold.mfld twoSheets).δ i (m.hom.app _ e).1 = z := fun i e z he =>
    (congrArg Subtype.val (SSet.δ_naturality_apply m.hom i e)).symm.trans
      ((congrArg (fun z => (m.hom.app _ z).1) (Subtype.ext he)).trans (hM z))
  exact ⟨(M x).1, (M y).1, hb x hx, hb y hy, fun e he h₁ h₀ =>
    h _ (hδ 1 ⟨e, he⟩ x h₁) (hδ 0 ⟨e, he⟩ y h₀)⟩

/-- `Mfld(B)` and `Disk(B)` under disjoint union are symmetric monoidal ∞-categories, and the
inclusion is a symmetric monoidal functor. -/
theorem isSymmetricMonoidal_mfldTensor_disk (B : CategoryOfBasics) :
    IsSymmetricMonoidal (BManifold.mfldTensor.proj B ⊤) ∧
      IsSymmetricMonoidal (BManifold.Disk.proj B ⊤) ∧
        IsSymMonFunctor (BManifold.Disk.proj B ⊤) (BManifold.mfldTensor.proj B ⊤)
          (BManifold.Disk B ⊤).ι :=
  ⟨BManifold.isSymmetricMonoidal_mfldTensor B ⊤, BManifold.isSymmetricMonoidal_diskProj B ⊤,
    BManifold.isSymMonFunctor_diskι B ⊤⟩

/-- The same holds for second countable manifolds, the default. -/
theorem isSymmetricMonoidal_secondCountable (B : CategoryOfBasics) :
    IsSymmetricMonoidal (BManifold.mfldTensor.proj B) ∧
      IsSymmetricMonoidal (BManifold.Disk.proj B) ∧
        IsSymMonFunctor (BManifold.Disk.proj B) (BManifold.mfldTensor.proj B)
          (BManifold.Disk B).ι :=
  ⟨BManifold.isSymmetricMonoidal_mfldTensor B _, BManifold.isSymmetricMonoidal_diskProj B _,
    BManifold.isSymMonFunctor_diskι B _⟩

/-- The manifolds over a manifold, and the disks over it, are an ∞-operad. -/
theorem isInfinityOperad_over {B : CategoryOfBasics} (X : BManifold B) :
    IsInfinityOperad (BManifold.MfldOver.proj X) ∧ IsInfinityOperad (BManifold.DiskOver.proj X) :=
  ⟨BManifold.isInfinityOperad_mfldOver X, BManifold.isInfinityOperad_diskOver X⟩

/-- `Disk(B)` is the smallest full symmetric monoidal subcategory of `Mfld(B)` with the basics.  It
has them, and a class `S` of `B`-manifolds with the basics has all disks if it is closed under
disjoint union: a coCartesian edge from a family with members in `S` ends at such a family. -/
theorem disk_generated_by_basics {B : CategoryOfBasics} :
    BManifold.IsBasic B ⊆ BManifold.IsDisk B ∧
      ∀ S : Set (BManifold B), BManifold.IsBasic B ⊆ S →
        (∀ e : (BManifold.mfldTensor B ⊤) _⦋1⦌,
          IsCoCartesianEdge (BManifold.mfldTensor.proj B ⊤) e →
          (∀ m h, (((BManifold.mfldTensor B ⊤).δ 1 e).lift (𝟙 _) m h).1 ∈ S) →
            ∀ m h, (((BManifold.mfldTensor B ⊤).δ 0 e).lift (𝟙 _) m h).1 ∈ S) →
        BManifold.IsDisk B ⊆ S :=
  ⟨fun M hM => ⟨Unit, inferInstance, fun _ => Snglr.of M.space, fun _ => 𝟙 _, fun _ => hM,
    fun i j h => (h (Subsingleton.elim i j)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩⟩,
    fun _ hb hu _ hM => Checks.DiskGeneration.mem_of_isDisk hb hu hM⟩

/-! ### The operads over a manifold -/

section Over

variable {O M C E : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C}

/-- A family of objects has, over it, the marks of its base. -/
theorem isDiscreteOver_marked {x : (BManifold.alongMembers π mem f) _⦋0⦌}
    (hd : IsDiscreteOver π x.base) : IsDiscreteOver (BManifold.marked.forget π mem f) x := by
  intro k θ z hz
  have hm : π.app k z.1.2 = O.map θ x.base :=
    z.2.trans (congrArg BManifold.Members.base hz)
  obtain ⟨⟨v, hv⟩, hθ, hu⟩ := hd θ z.1.2 hm
  refine ⟨⟨⟨(x, v), hv⟩, rfl⟩, Subtype.ext (Prod.ext hz.symm hθ), ?_⟩
  rintro ⟨⟨⟨x', v'⟩, hv'⟩, hx'⟩ h
  obtain rfl : x' = x := hx'
  exact Subtype.ext (Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val (hu ⟨v', hv'⟩ (congrArg (fun w => w.1.2) h)))))

end Over

variable {W : SSet.{1}}

/-- An object over itself. -/
theorem exists_slice_self (X : W _⦋0⦌) :
    ∃ s : altSliceOver (Y := Δ[0]) (SSet.const X) _⦋0⦌,
      (altSliceOver.forget _).app _ s = X := by
  refine ⟨⟨(SSet.const X, SSet.const X), ?_, ?_⟩, ?_⟩
  · rw [SSet.comp_const, SSet.comp_const]
  · rw [SSet.comp_const, SSet.comp_const]
  · change W.map _ X = X
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
    exact Functor.map_id_apply _ _ _

/-- The arrow of an object of the slice. -/
theorem exists_edge_of_slice {X : W _⦋0⦌} (s : altSliceOver (Y := Δ[0]) (SSet.const X) _⦋0⦌) :
    ∃ e : W _⦋1⦌, W.δ 1 e = (altSliceOver.forget _).app _ s ∧ W.δ 0 e = X := by
  obtain ⟨⟨G, v⟩, h0, h1⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  refine ⟨G.app _ ((z, z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ?_, ?_⟩
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌))
      (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u)))
    refine (SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌))
      (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u))).trans ?_)
    · refine (SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _) ?_)
      exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
        (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
        (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
    · change W.map _ X = X
      rw [show SimplexCategory.const ⦋0⦌ _ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
      exact Functor.map_id_apply _ _ _

/-- The underlying ∞-category of `Mfld(B)_{/X}` is the slice of `Mfld(B)` over `X`, and its map to
that of `Mfld(B)` under disjoint union is the projection of the slice to `Mfld(B)`. -/
theorem exists_iso_underlying_mfldOver (X : BManifold B) :
    ∃ (m : (underlying (BManifold.MfldOver.proj X) : SSet.{1}) ≅
          altSliceOver (Y := Δ[0]) (W := BManifold.mfld B) (SSet.const X))
        (m₀ : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) ≅ BManifold.mfldOn B ⊤),
      m.hom ≫ altSliceOver.forget _ =
        Subcomplex.fromPreimage (underlying (BManifold.mfldTensor.proj B ⊤))
          (BManifold.MfldOver.toMfld X) ≫ m₀.hom ≫ Subcomplex.ι _ :=
  ⟨BManifold.colourIso X, @asIso _ _ _ _ _ (BManifold.isIso_theMember (BManifold.forgetOn B ⊤)),
    congrArg (· ≫ Subcomplex.ι _) (BManifold.colourIso_comp X)⟩

/-- The underlying ∞-category of `Disk(B)_{/X}` is the full part of that slice on the disks. -/
theorem exists_iso_underlying_diskOver (X : BManifold B) :
    ∃ (m : (underlying (BManifold.DiskOver.proj X) : SSet.{1}) ≅
          (InfinityCat.fullSubcomplex
            (altSliceOver (Y := Δ[0]) (W := BManifold.mfld B) (SSet.const X))
            ((altSliceOver.forget _).app _ ⁻¹' BManifold.IsDisk B) : SSet.{1}))
        (m₀ : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) ≅ BManifold.mfldOn B ⊤),
      m.hom ≫ Subcomplex.ι _ ≫ altSliceOver.forget _ =
        Subcomplex.fromPreimage (underlying (BManifold.mfldTensor.proj B ⊤))
          ((BManifold.DiskOver X).ι ≫ BManifold.MfldOver.toMfld X) ≫ m₀.hom ≫ Subcomplex.ι _ :=
  ⟨BManifold.underlyingFullIso (BManifold.colourIso X).hom
      (BManifold.mem_diskFamilies_iff_colour X),
    @asIso _ _ _ _ _ (BManifold.isIso_theMember (BManifold.forgetOn B ⊤)),
    congrArg (Subcomplex.fromPreimage (underlying (BManifold.MfldOver.proj X))
      (BManifold.DiskOver X).ι ≫ · ≫ Subcomplex.ι _) (BManifold.colourIso_comp X)⟩

/-- The marked member of a family is its member at the mark. -/
theorem member_marked_eq {z : (BManifold.mfldTensorMarked B) _⦋0⦌}
    {x : (BManifold.mfldTensor B ⊤) _⦋0⦌} (hz : (BManifold.marked.forget _ _ _).app _ z = x)
    {v : snglrMarkedNerve _⦋0⦌} (hv : z.1.2 = v) (h) :
    (BManifold.mfldTensorMarked.member B).app _ z = (x.lift (𝟙 _) v h).1 := by
  obtain ⟨⟨x', v'⟩, hv'⟩ := z
  obtain rfl : x' = x := hz
  obtain rfl : v' = v := hv
  rfl

/-- Every finite list of `B`-manifolds with maps to `X`, overlapping or not, is exactly one family
over `X`. -/
theorem existsUnique_familyOver (X : BManifold B) (n : ℕ) (M : Fin n → BManifold B)
    (s : ∀ i, {s : altSliceOver (Y := Δ[0]) (W := BManifold.mfld B) (SSet.const X) _⦋0⦌ //
      (altSliceOver.forget _).app _ s = M i}) :
    ∃! y : (BManifold.MfldOver X) _⦋0⦌,
      ((BManifold.MfldOver.toMfld X).app _ y).base = famVertex ⟨n, fun i => (M i).space⟩ ∧
        ∀ i z h, z.1.2 = ptVertex ⟨n, fun i => (M i).space⟩ i → y.lift (𝟙 _) z h = (s i).1 := by
  let F : SnglrFam := ⟨n, fun i => (M i).space⟩
  obtain ⟨x, ⟨hx, hl⟩, hu⟩ := exists_family B F fun i => ⟨M i, (snglrNerve.vertex_space _).symm⟩
  have hd : IsDiscreteOver (BManifold.marked.forget snglrMarkedNerve.forget
      snglrMarkedNerve.member (BManifold.forgetOn B ⊤)) x :=
    isDiscreteOver_marked (hx ▸ isDiscreteOver_famVertex F)
  choose idx hidx using fun z : {z : (BManifold.mfldTensorMarked B) _⦋0⦌ //
      (BManifold.marked.forget _ _ _).app _ z = x} =>
    exists_ptVertex F z.1.1.2 (z.1.2.trans ((congrArg BManifold.Members.base z.2).trans hx))
  have hpt i : snglrMarkedNerve.forget.app _ (ptVertex F i) = snglrTensorNerve.map (𝟙 _) x.base :=
    (forget_ptVertex F i).trans (hx.symm.trans (Functor.map_id_apply snglrTensorNerve _ _).symm)
  let y : (BManifold.MfldOver X) _⦋0⦌ := vertexOf hd (fun z => (s (idx z)).1) fun z =>
    (s (idx z)).2.trans ((member_marked_eq z.2 (hidx z).symm (hpt _)).trans (hl _ _)).symm
  have hy i z h (hz : z.1.2 = ptVertex F i) : y.lift (𝟙 _) z h = (s i).1 :=
    (lift_vertexOf hd _ _ z h).trans
      (congrArg (fun j => (s j).1) (ptVertex_injective F ((hidx _).trans hz)))
  refine ⟨y, ⟨hx, hy⟩, fun y' ⟨hy₁, hy₂⟩ => ?_⟩
  have hb : y'.base = x := hu _ ⟨hy₁, fun i h => ?_⟩
  · refine vertex_ext hd hb rfl fun z h₁ h₂ => ?_
    obtain ⟨i, hi⟩ := exists_ptVertex F z.1.2 (z.2.trans ((congrArg BManifold.Members.base
      (h₂.trans (Functor.map_id_apply _ _ _))).trans hx))
    exact (hy₂ i z h₁ hi.symm).trans (hy i z h₂ hi.symm).symm
  · let z : (BManifold.mfldTensorMarked B) _⦋0⦌ :=
      ⟨(y'.base, ptVertex F i), h.trans (Functor.map_id_apply _ _ _)⟩
    have hz : (BManifold.marked.forget _ _ _).app _ z =
        (BManifold.mfldTensor B ⊤).map (𝟙 _) y'.base :=
      (Functor.map_id_apply (BManifold.mfldTensor B ⊤) _ y'.base).symm
    exact (y'.over (𝟙 _) z hz).symm.trans ((congrArg _ (hy₂ i z hz rfl)).trans (s i).2)

/-- The manifold of a family for all basics at a member. -/
theorem forget_member_marked {X : SnglrFam} {i : Fin X.card}
    {z : (BManifold.mfldTensorMarked allBasics) _⦋0⦌} (hi : z.1.2 = ptVertex X i) :
    (BManifold.forget allBasics).app _
      ((BManifold.mfldTensorMarked.member allBasics).app _ z) =
      snglrNerve.vertex (X.mem i) :=
  (z.1.1.over _ _ _).trans ((congrArg _ hi).trans (member_ptVertex X i))

/-- Over the point, the point taken twice is an object, and nothing leads from it to the point
over the fold: the members overlap in the point and morphisms are disjointly embedded. -/
theorem diskOver_overlapping (P : BManifold allBasics)
    (hP : (BManifold.forget allBasics).app _ P = snglrNerve.vertex pt) :
    ∃ y : (BManifold.MfldOver P) _⦋0⦌,
      y ∈ (BManifold.DiskOver P).obj (op ⦋0⦌) ∧
      ((BManifold.MfldOver.toMfld P).app _ y).base = famVertex pair ∧
      ¬ ∃ e, (BManifold.MfldOver P).δ 1 e = y ∧
        ((BManifold.MfldOver.toMfld P).app _ ((BManifold.MfldOver P).δ 0 e)).base =
          famVertex (SnglrFam.single pt) ∧
        (BManifold.MfldOver.proj P).app _ e = foldPair := by
  obtain ⟨x, hx, -⟩ := exists_famAll pair
  have hd : IsDiscreteOver (BManifold.marked.forget snglrMarkedNerve.forget
      snglrMarkedNerve.member (BManifold.forgetOn allBasics ⊤)) x :=
    isDiscreteOver_marked (hx ▸ isDiscreteOver_famVertex pair)
  obtain ⟨s, hs⟩ := exists_slice_self P
  let y : (BManifold.MfldOver P) _⦋0⦌ := vertexOf hd (fun _ => s) fun z => by
    obtain ⟨⟨⟨x', v⟩, hv⟩, hx'⟩ := z
    obtain rfl : x' = x := hx'
    obtain ⟨i, rfl⟩ := exists_ptVertex pair v (hv.trans hx)
    refine hs.trans ((forget_bijective _).1 ?_)
    exact hP.trans (forget_member_marked (X := pair) (i := i) rfl).symm
  refine ⟨y, ?_, hx, ?_⟩
  · rw [BManifold.DiskOver, vertex_mem_fullSubcomplex_iff]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((mem_disk_allBasics hx).2 fun _ => pt_isDisk)
  · rintro ⟨e, h₁, h₀, hp⟩
    let t := BManifold.MfldOver.toMfld P
    refine (mfldTensor_edges_over_fold x hx).2 ⟨t.app _ e, ?_, ?_, hp⟩
    · exact (SSet.δ_naturality_apply t 1 e).symm.trans (congrArg (t.app _) h₁)
    · exact (congrArg BManifold.Members.base (SSet.δ_naturality_apply t 0 e)).symm.trans h₀

/-- The disks over a manifold are the families over it that are families of disks. -/
theorem mem_diskOver_iff {B : CategoryOfBasics} (X : BManifold B)
    (y : (BManifold.MfldOver X) _⦋0⦌) :
    y ∈ (BManifold.DiskOver X).obj (op ⦋0⦌) ↔
      (BManifold.MfldOver.toMfld X).app _ y ∈ (BManifold.Disk B ⊤).obj (op ⦋0⦌) := by
  rw [BManifold.DiskOver, BManifold.Disk, vertex_mem_fullSubcomplex_iff,
    vertex_mem_fullSubcomplex_iff, Set.mem_preimage]

/-- A colour of `Disk(B)_{/X}` may be disconnected, or a disk of positive dimension: two points
over themselves, and the line over itself. -/
theorem disk_over_itself (M : SnglrInfty) (hM : M = two ∨ M = Conical.euclidean 1)
    (X : BManifold allBasics) (hX : (BManifold.forget allBasics).app _ X = snglrNerve.vertex M) :
    ∃ y : (BManifold.MfldOver X) _⦋0⦌,
      ((BManifold.MfldOver.toMfld X).app _ y).base = famVertex (SnglrFam.single M) ∧
      y ∈ (BManifold.DiskOver X).obj (op ⦋0⦌) := by
  obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single M)
  have hd : IsDiscreteOver (BManifold.marked.forget snglrMarkedNerve.forget
      snglrMarkedNerve.member (BManifold.forgetOn allBasics ⊤)) x :=
    isDiscreteOver_marked (hx ▸ isDiscreteOver_famVertex _)
  obtain ⟨s, hs⟩ := exists_slice_self X
  let y : (BManifold.MfldOver X) _⦋0⦌ := vertexOf hd (fun _ => s) fun z => by
    obtain ⟨⟨⟨x', v⟩, hv⟩, hx'⟩ := z
    obtain rfl : x' = x := hx'
    obtain ⟨i, rfl⟩ := exists_ptVertex _ v (hv.trans hx)
    refine hs.trans ((forget_bijective _).1 ?_)
    exact hX.trans (forget_member_marked (X := SnglrFam.single M) (i := i) rfl).symm
  refine ⟨y, hx, (mem_diskOver_iff X y).2 ((mem_disk_allBasics hx).2 fun _ => ?_)⟩
  rcases hM with rfl | rfl
  · obtain ⟨T, hT, hT', -⟩ := exists_disk_not_isBasic
    exact ⟨T, hT', hT⟩
  · exact line_isDisk

/-- A colour of `Mfld(B)_{/X}` need be no disk: the circle over itself. -/
theorem circle_over_itself (C : BManifold allBasics)
    (hC : (BManifold.forget allBasics).app _ C = snglrNerve.vertex Conical.circle) :
    ∃ y : (BManifold.MfldOver C) _⦋0⦌,
      ((BManifold.MfldOver.toMfld C).app _ y).base = famVertex (SnglrFam.single Conical.circle) ∧
      y ∉ (BManifold.DiskOver C).obj (op ⦋0⦌) := by
  obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single Conical.circle)
  have hd : IsDiscreteOver (BManifold.marked.forget snglrMarkedNerve.forget
      snglrMarkedNerve.member (BManifold.forgetOn allBasics ⊤)) x :=
    isDiscreteOver_marked (hx ▸ isDiscreteOver_famVertex _)
  obtain ⟨s, hs⟩ := exists_slice_self C
  let y : (BManifold.MfldOver C) _⦋0⦌ := vertexOf hd (fun _ => s) fun z => by
    obtain ⟨⟨⟨x', v⟩, hv⟩, hx'⟩ := z
    obtain rfl : x' = x := hx'
    obtain ⟨i, rfl⟩ := exists_ptVertex _ v (hv.trans hx)
    refine hs.trans ((forget_bijective _).1 ?_)
    exact hC.trans (forget_member_marked (X := SnglrFam.single Conical.circle) (i := i) rfl).symm
  refine ⟨y, hx, fun h => ?_⟩
  rw [BManifold.DiskOver, vertex_mem_fullSubcomplex_iff] at h
  refine disk_examples.2.2.2.2 x hx ?_
  rw [BManifold.Disk, vertex_mem_fullSubcomplex_iff]
  exact h

/-- No edge leads from the point to the empty manifold. -/
theorem no_edge_pt_empty (e : (BManifold.mfld allBasics) _⦋1⦌)
    (h₁ : (BManifold.forget allBasics).app _ ((BManifold.mfld allBasics).δ 1 e) =
      snglrNerve.vertex pt)
    (h₀ : (BManifold.forget allBasics).app _ ((BManifold.mfld allBasics).δ 0 e) =
      snglrNerve.vertex Conical.emptySpace) : False := by
  let u := BManifold.forget allBasics
  obtain ⟨g⟩ := Topology.snglrNerve.nonempty_hom (u.app _ e)
    (v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (w := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Fin.zero_le _)
  have e₁ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (u.app _ e) =
      snglrNerve.vertex pt := by
    refine Eq.trans ?_ h₁
    refine (NatTrans.naturality_apply u _ e).symm.trans (congrArg (u.app _) ?_)
    exact congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfld allBasics).map a.op e)
      (by ext i; fin_cases i; rfl)
  have e₀ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (u.app _ e) =
      snglrNerve.vertex Conical.emptySpace := by
    refine Eq.trans ?_ h₀
    refine (NatTrans.naturality_apply u _ e).symm.trans (congrArg (u.app _) ?_)
    exact congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfld allBasics).map a.op e)
      (by ext i; fin_cases i; rfl)
  rw [e₁, e₀] at g
  exact (g.1 ((0 : Fin 0 → ℝ), (0 : EuclideanSpace ℝ (Fin 0))) : PEmpty).elim

/-- A colour comes with a map to `X`: none with a point in it lies over the empty manifold. -/
theorem no_colour_over_empty (Z : BManifold allBasics)
    (hZ : (BManifold.forget allBasics).app _ Z = snglrNerve.vertex Conical.emptySpace) :
    ¬ ∃ y : (BManifold.DiskOver Z : SSet.{1}) _⦋0⦌,
      ((BManifold.MfldOver.toMfld Z).app _ y.1).base = famVertex (SnglrFam.single pt) := by
  rintro ⟨⟨y, _⟩, hx⟩
  let x := (BManifold.MfldOver.toMfld Z).app _ y
  have hv : snglrMarkedNerve.forget.app _ (ptVertex (SnglrFam.single pt) (0 : Fin 1)) = x.base :=
    (forget_ptVertex _ _).trans hx.symm
  let z : (BManifold.mfldTensorMarked allBasics) _⦋0⦌ := ⟨(x, _), hv⟩
  have hz : (BManifold.marked.forget _ _ _).app _ z =
      (BManifold.mfldTensor allBasics ⊤).map (𝟙 _) y.base :=
    (Functor.map_id_apply (BManifold.mfldTensor allBasics ⊤) _ y.base).symm
  let s := y.lift (𝟙 _) z hz
  have hs : (altSliceOver.forget _).app _ s =
      (BManifold.mfldTensorMarked.member allBasics).app _ z := y.over _ z hz
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_slice s
  refine no_edge_pt_empty e ?_ ((congrArg _ h₀).trans hZ)
  rw [h₁, hs]
  exact forget_member_marked (z := z) rfl

/-! ### The ordinary versions -/

open BManifold (exists_pullback fst_snd_eq pullback_ext)

/-- The objects of the barred categories are the families of `B`-manifolds. -/
theorem toMfld_bijective (B : CategoryOfBasics) :
    Function.Bijective ((BManifold.mfldTensorBar.toMfld B).app (op ⦋0⦌)) := by
  refine ⟨fun a b h => pullback_ext _ _ (CoherentNerve.ofNerve_app_injective _ _ ?_) h, fun x => ?_⟩
  · exact (fst_snd_eq _ _ a).trans ((congrArg _ h).trans (fst_snd_eq _ _ b).symm)
  · obtain ⟨X, hX⟩ := exists_eq_famVertex x.base
    obtain ⟨c, -, hc⟩ := exists_pullback (n := op ⦋0⦌) (CoherentNerve.ofNerve SnglrFam)
      (BManifold.alongMembers.toBase _ _ _ : BManifold.mfldTensor B ⊤ ⟶ snglrTensorNerve)
      (ComposableArrows.mk₀ X) x hX.symm
    exact ⟨c, hc⟩

/-- The barred disks are the disks. -/
theorem mem_diskBar_iff (B : CategoryOfBasics) (x : (BManifold.mfldTensorBar B) _⦋0⦌) :
    x ∈ (BManifold.DiskBar B).obj (op ⦋0⦌) ↔
      (BManifold.mfldTensorBar.toMfld B).app _ x ∈ (BManifold.Disk B ⊤).obj (op ⦋0⦌) := by
  rw [BManifold.DiskBar, BManifold.Disk, vertex_mem_fullSubcomplex_iff,
    vertex_mem_fullSubcomplex_iff, Set.mem_preimage]

/-- Example and non-example in the barred category: the family of one line is a barred disk and
the family of one circle is none. -/
theorem diskBar_line_circle :
    (∃ x, ((BManifold.mfldTensorBar.toMfld allBasics).app (op ⦋0⦌) x).base =
        famVertex SnglrFamSanity.line ∧ x ∈ (BManifold.DiskBar allBasics).obj (op ⦋0⦌)) ∧
      ∃ x, ((BManifold.mfldTensorBar.toMfld allBasics).app (op ⦋0⦌) x).base =
        famVertex (SnglrFam.single Conical.circle) ∧
          x ∉ (BManifold.DiskBar allBasics).obj (op ⦋0⦌) := by
  obtain ⟨y, hy⟩ := (mfldTensor_allBasics (op ⦋0⦌)).2 (famVertex SnglrFamSanity.line)
  obtain ⟨z, hz⟩ :=
    (mfldTensor_allBasics (op ⦋0⦌)).2 (famVertex (SnglrFam.single Conical.circle))
  obtain ⟨x, hx⟩ := (toMfld_bijective allBasics).2 y
  obtain ⟨x', hx'⟩ := (toMfld_bijective allBasics).2 z
  exact ⟨⟨x, hx ▸ hy, (mem_diskBar_iff _ _).2 (disk_basics_line_naturals.2.1 _ (hx ▸ hy))⟩,
    x', hx' ▸ hz, fun h => disk_examples.2.2.2.2 _ (hx' ▸ hz) ((mem_diskBar_iff _ _).1 h)⟩

/-- Over a base on whose vertices the families are lines, a simplex is one of disks. -/
theorem mem_disk_of_lines {n : SimplexCategoryᵒᵖ} {x : (BManifold.mfldTensor allBasics ⊤).obj n}
    (h : ∀ v : ⦋0⦌ ⟶ n.unop, snglrTensorNerve.map v.op x.base = famVertex SnglrFamSanity.line) :
    x ∈ (BManifold.Disk allBasics ⊤).obj n := fun v =>
  (vertex_mem_fullSubcomplex_iff _).1 (disk_basics_line_naturals.2.1 _ (h v))

/-- Morphisms between disks may be isotopic and different; in the barred category of disks, of
the ordinary category, they are then equal. -/
theorem diskBar_discrete :
    (∃ S : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋2⦌,
      (∃ v : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌,
        (BManifold.Disk allBasics ⊤ : SSet.{1}).δ 0 S =
          (BManifold.Disk allBasics ⊤ : SSet.{1}).σ 0 v) ∧
      (BManifold.Disk allBasics ⊤ : SSet.{1}).δ 1 S ≠
        (BManifold.Disk allBasics ⊤ : SSet.{1}).δ 2 S) ∧
    ∀ S : (BManifold.DiskBar allBasics : SSet.{1}) _⦋2⦌,
      (∃ v : (BManifold.DiskBar allBasics : SSet.{1}) _⦋0⦌,
        (BManifold.DiskBar allBasics : SSet.{1}).δ 0 S =
          (BManifold.DiskBar allBasics : SSet.{1}).σ 0 v) →
      (BManifold.DiskBar allBasics : SSet.{1}).δ 1 S =
        (BManifold.DiskBar allBasics : SSet.{1}).δ 2 S := by
  let b := BManifold.toFamilies allBasics
  constructor
  · obtain ⟨f, g, hfg, S, h₀, h₁, h₂⟩ := SnglrFamSanity.exists_isotopy
    obtain ⟨x, hx⟩ := (mfldTensor_allBasics (op ⦋2⦌)).2 S
    have hv : ∀ i : Fin 3, S.obj ⟨⟨i⟩⟩ = SnglrFamSanity.line := by
      have hs : ∀ (k : Fin 3) (e : snglrTensorNerve _⦋1⦌) (j : Fin 2),
          snglrTensorNerve.δ k S = e → S.obj ⟨⟨k.succAbove j⟩⟩ = e.obj ⟨⟨j⟩⟩ := by
        rintro k e j rfl
        rfl
      intro i
      fin_cases i
      · exact (hs 2 _ 0 h₂).trans rfl
      · exact (hs 2 _ 1 h₂).trans rfl
      · exact (hs 1 _ 1 h₁).trans rfl
    have hm : x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋2⦌) := mem_disk_of_lines fun v => by
      obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      rw [show x.base = S from hx]
      exact (eq_ofNerve_mk₀ _).trans (congrArg famVertex (hv i))
    obtain ⟨y, hy⟩ := (mfldTensor_allBasics (op ⦋0⦌)).2 (famVertex SnglrFamSanity.line)
    refine ⟨⟨x, hm⟩, ⟨⟨y, mem_disk_of_lines fun v => ?_⟩, ?_⟩, fun h => hfg ?_⟩
    · rw [show y.base = famVertex SnglrFamSanity.line from hy, Subsingleton.elim v (𝟙 _), op_id,
        Functor.map_id_apply]
    · refine Subtype.ext ((mfldTensor_allBasics (op ⦋1⦌)).1 ?_)
      refine (SSet.δ_naturality_apply b 0 x).trans ?_
      refine Eq.trans ?_ (SSet.σ_naturality_apply b (n := 0) 0 y).symm
      rw [show b.app _ x = S from hx, show b.app _ y = famVertex SnglrFamSanity.line from hy, h₀]
      refine Eq.trans ?_ (SSet.σ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _)
      exact congrArg _ (nerve.σ₀_mk₀_eq _).symm
    · have h' := congrArg (fun z : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋1⦌ => b.app _ z.1) h
      have hd : snglrTensorNerve.δ 1 S = snglrTensorNerve.δ 2 S := by
        rw [← show b.app _ x = S from hx]
        exact (SSet.δ_naturality_apply b 1 x).symm.trans (h'.trans (SSet.δ_naturality_apply b 2 x))
      have he := CoherentNerve.ofNerve_app_injective SnglrFam _ (h₁.symm.trans (hd.trans h₂))
      obtain ⟨_, _, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 he
      simpa using e
  · rintro ⟨S, hS⟩ ⟨⟨v, hv'⟩, h⟩
    let p : BManifold.mfldTensorBar allBasics ⟶ nerve SnglrFam := Limits.pullback.fst _ _
    have h0 : (nerve SnglrFam).δ 0 (p.app _ S) = (nerve SnglrFam).σ 0 (p.app _ v) :=
      (SSet.δ_naturality_apply p 0 S).symm.trans
        ((congrArg (p.app _) (congrArg Subtype.val h)).trans (SSet.σ_naturality_apply p 0 v))
    have key : ∀ (T : ComposableArrows SnglrFam 2) (a : ComposableArrows SnglrFam 0),
        (nerve SnglrFam).δ 0 T = (nerve SnglrFam).σ 0 a →
          (nerve SnglrFam).δ 1 T = (nerve SnglrFam).δ 2 T := by
      intro T a ha
      obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective a
      obtain ⟨P, Q, R, f, g, rfl⟩ := ComposableArrows.mk₂_surjective T
      rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at ha
      obtain ⟨e₀, e₁, hg⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ha
      subst e₀
      subst e₁
      simp only [eqToHom_refl, Category.comp_id] at hg
      subst hg
      rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, Category.comp_id]
    have hp : p.app _ ((BManifold.mfldTensorBar allBasics).δ 1 S) =
        p.app _ ((BManifold.mfldTensorBar allBasics).δ 2 S) :=
      (SSet.δ_naturality_apply p 1 S).trans
        ((key _ _ h0).trans (SSet.δ_naturality_apply p 2 S).symm)
    refine Subtype.ext (pullback_ext _ _ hp ((mfldTensor_allBasics (op ⦋1⦌)).1 ?_))
    exact (fst_snd_eq _ _ _).symm.trans ((congrArg _ hp).trans (fst_snd_eq _ _ _))

/-- Under disjoint union the barred disks are symmetric monoidal as well, so each map of index sets
lifts, and so is their functor to `Disk(B)`. -/
theorem isSymmetricMonoidal_diskBar (B : CategoryOfBasics) :
    IsSymmetricMonoidal (BManifold.DiskBar.proj B) ∧
      ∃ F : (BManifold.DiskBar B : SSet.{1}) ⟶ (BManifold.Disk B ⊤ : SSet.{1}),
        F ≫ (BManifold.Disk B ⊤).ι =
            (BManifold.DiskBar B).ι ≫ BManifold.mfldTensorBar.toMfld B ∧
          IsSymMonFunctor (BManifold.DiskBar.proj B) (BManifold.Disk.proj B ⊤) F :=
  ⟨Checks.BarredDisks.isSymmetricMonoidal_diskBar B, Checks.BarredDisks.exists_isSymMonFunctor B⟩

/-- With all basics allowed the barred families are the ordinary category of families, so
without isotopies. -/
theorem mfldTensorBar_allBasics :
    Nonempty (BManifold.mfldTensorBar allBasics ≅ (nerve SnglrFam : SSet.{1})) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((BManifold.toFamilies allBasics).app d) :=
    (CategoryTheory.isIso_iff_bijective _).2 (mfldTensor_allBasics d)
  have hiso : IsIso (C := SSet.{1}) (BManifold.toFamilies allBasics) := NatIso.isIso_of_isIso_app _
  have hfst := (IsPullback.of_hasPullback (CoherentNerve.ofNerve SnglrFam :
    nerve SnglrFam ⟶ snglrTensorNerve) (BManifold.toFamilies allBasics)).isIso_fst_of_isIso hiso
  exact ⟨@asIso _ _ _ _ _ hfst⟩

/-- The underlying category of the barred `Mfld(B)_{/X}` is the slice over `X` of the ordinary
category of `B`-manifolds, and its map to that of the barred `Mfld(B)` is the projection. -/
theorem exists_iso_underlying_mfldBarOver (X : (BManifold.category B) _⦋0⦌) :
    ∃ (m : (underlying (BManifold.MfldBarOver.proj X) : SSet.{1}) ≅
          altSliceOver (Y := Δ[0]) (W := BManifold.category B) (SSet.const X))
        (m₀ : (underlying (BManifold.mfldTensorBar.proj B) : SSet.{1}) ≅ BManifold.category B),
      m.hom ≫ altSliceOver.forget _ =
        Subcomplex.fromPreimage (underlying (BManifold.mfldTensorBar.proj B))
          (BManifold.MfldBarOver.toMfldBar X) ≫ m₀.hom :=
  ⟨asIso (BManifold.barColour X), BManifold.barUnderlyingIso B, BManifold.barColour_comp X⟩

/-- The underlying category of the barred `Disk(B)_{/X}` is the full part of that slice on the
disks. -/
theorem exists_iso_underlying_diskBarOver (X : (BManifold.category B) _⦋0⦌) :
    ∃ (m : (underlying (BManifold.DiskBarOver.proj X) : SSet.{1}) ≅
          (InfinityCat.fullSubcomplex
            (altSliceOver (Y := Δ[0]) (W := BManifold.category B) (SSet.const X))
            ((altSliceOver.forget _ ≫ Limits.pullback.snd _ _).app _ ⁻¹' BManifold.IsDisk B) :
              SSet.{1}))
        (m₀ : (underlying (BManifold.mfldTensorBar.proj B) : SSet.{1}) ≅ BManifold.category B),
      m.hom ≫ Subcomplex.ι _ ≫ altSliceOver.forget _ =
        Subcomplex.fromPreimage (underlying (BManifold.mfldTensorBar.proj B))
          ((BManifold.DiskBarOver X).ι ≫ BManifold.MfldBarOver.toMfldBar X) ≫ m₀.hom :=
  ⟨BManifold.underlyingFullIso (BManifold.barColour X) (BManifold.mem_diskBar_iff_colour X),
    BManifold.barUnderlyingIso B,
    congrArg (Subcomplex.fromPreimage (underlying (BManifold.MfldBarOver.proj X))
      (BManifold.DiskBarOver X).ι ≫ ·) (BManifold.barColour_comp X)⟩

/-- Over a vertex of barred families the marks are those of the members. -/
theorem isDiscreteOver_bar {B : CategoryOfBasics} (x : (BManifold.mfldTensorBar B) _⦋0⦌) :
    IsDiscreteOver (Limits.pullback.fst _ _ :
      BManifold.mfldTensorBarMarked B ⟶ BManifold.mfldTensorBar B) x := by
  intro k θ z hz
  let nf : (nerve SnglrFamPt : SSet.{1}) ⟶ nerve SnglrFam :=
    nerveMap (CoherentNerve.underlying SnglrFamPt.forget)
  let q : BManifold.mfldTensorBar B ⟶ nerve SnglrFam := Limits.pullback.fst _ _
  let sn : BManifold.mfldTensorBarMarked B ⟶ nerve SnglrFamPt := Limits.pullback.snd _ _
  let o : (nerve SnglrFam : SSet.{1}) ⟶ snglrTensorNerve := CoherentNerve.ofNerve SnglrFam
  obtain ⟨X, hX⟩ := exists_eq_famVertex (o.app _ (q.app _ x))
  have h : snglrMarkedNerve.forget.app k ((CoherentNerve.ofNerve SnglrFamPt).app k (sn.app k z)) =
      snglrTensorNerve.map θ (famVertex X) := by
    rw [← hX]
    refine (BManifold.forget_ofNerve _).trans ?_
    refine (congrArg _ ((fst_snd_eq _ _ z).symm.trans (congrArg (q.app k) hz))).trans ?_
    exact (congrArg _ (NatTrans.naturality_apply q θ x)).trans (NatTrans.naturality_apply o θ _)
  obtain ⟨i, hi, huniq⟩ := existsUnique_ptVertex X θ _ h
  obtain ⟨c, hc₁, hc₂⟩ := exists_pullback q nf x (ComposableArrows.mk₀ ⟨X, i⟩)
    (CoherentNerve.ofNerve_app_injective SnglrFam _ ((hX.trans (forget_ptVertex X i).symm).trans
      (BManifold.forget_ofNerve _)))
  refine ⟨⟨c, hc₁⟩, pullback_ext _ _ ?_ (CoherentNerve.ofNerve_app_injective SnglrFamPt _ ?_), ?_⟩
  · exact (NatTrans.naturality_apply (Limits.pullback.fst q nf) θ c).trans
      ((congrArg _ hc₁).trans hz.symm)
  · refine ((congrArg _ (NatTrans.naturality_apply sn θ c)).trans ?_).trans hi
    exact (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrFamPt) θ _).trans
      (congrArg (fun w => snglrMarkedNerve.map θ ((CoherentNerve.ofNerve SnglrFamPt).app _ w)) hc₂)
  · rintro ⟨c', hc'⟩ hz'
    have h' : snglrMarkedNerve.forget.app _ ((CoherentNerve.ofNerve SnglrFamPt).app _ (sn.app _ c'))
        = famVertex X := by
      refine (BManifold.forget_ofNerve _).trans (Eq.trans (congrArg _ ?_) hX)
      exact (fst_snd_eq _ _ c').symm.trans (congrArg (q.app _) hc')
    obtain ⟨j, hj⟩ := exists_ptVertex X _ h'
    refine Subtype.ext (pullback_ext _ _ (hc'.trans hc₁.symm) ?_)
    refine CoherentNerve.ofNerve_app_injective SnglrFamPt _ (hj.symm.trans ?_)
    refine (congrArg (ptVertex X) (huniq j ?_)).trans (congrArg _ hc₂.symm)
    refine (congrArg (snglrMarkedNerve.map θ) hj).trans (Eq.trans ?_
      (congrArg (fun w => (CoherentNerve.ofNerve SnglrFamPt).app k (sn.app k w)) hz'))
    exact ((congrArg _ (NatTrans.naturality_apply sn θ c')).trans
      (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrFamPt) θ _)).symm

/-- In the barred operad, too, every finite list of `B`-manifolds embedded in `X` is exactly one
family over `X`. -/
theorem existsUnique_familyBarOver (X : (BManifold.category B) _⦋0⦌) (n : ℕ)
    (M : Fin n → BManifold B)
    (s : ∀ i, {s : altSliceOver (Y := Δ[0]) (W := BManifold.category B) (SSet.const X) _⦋0⦌ //
      (altSliceOver.forget _ ≫ Limits.pullback.snd _ _).app _ s = M i}) :
    ∃! y : (BManifold.MfldBarOver X) _⦋0⦌,
      ((BManifold.MfldBarOver.toMfldBar X ≫ BManifold.mfldTensorBar.toMfld B).app _ y).base =
          famVertex ⟨n, fun i => (M i).space⟩ ∧
        ∀ i z h, ((BManifold.mfldTensorBarMarked.toMarked B).app _ z).1.2 =
          ptVertex ⟨n, fun i => (M i).space⟩ i → y.lift (𝟙 _) z h = (s i).1 := by
  let F : SnglrFam := ⟨n, fun i => (M i).space⟩
  obtain ⟨x₀, ⟨hx₀, hl⟩, hu⟩ := exists_family B F fun i => ⟨M i, (snglrNerve.vertex_space _).symm⟩
  obtain ⟨x, hx⟩ := (toMfld_bijective B).2 x₀
  let b : BManifold.mfldTensorBarMarked B ⟶ BManifold.mfldTensorBar B := Limits.pullback.fst _ _
  let t := BManifold.mfldTensorBarMarked.toMarked B
  have hmark z (hz : b.app _ z = x) : ∃ i, ptVertex F i = (t.app _ z).1.2 :=
    exists_ptVertex F _ ((t.app _ z).2.trans
      ((congrArg (fun w => ((BManifold.mfldTensorBar.toMfld B).app _ w).base) hz).trans
        ((congrArg BManifold.Members.base hx).trans hx₀)))
  have hmem z : (Limits.pullback.snd _ _ : BManifold.category B ⟶ BManifold.mfld B).app _
      ((BManifold.mfldTensorBarMarked.member B).app _ z) =
      (BManifold.mfldTensorMarked.member B).app _ (t.app _ z) :=
    ConcreteCategory.congr_hom (congr_app (Limits.pullback.lift_snd _ _ _ :
      BManifold.mfldTensorBarMarked.member B ≫ Limits.pullback.snd _ _ = _) (op ⦋0⦌)) z
  choose idx hidx using fun z : {z // b.app _ z = x} => hmark z.1 z.2
  have hpt i : snglrMarkedNerve.forget.app _ (ptVertex F i) = snglrTensorNerve.map (𝟙 _) x₀.base :=
    (forget_ptVertex F i).trans (hx₀.symm.trans (Functor.map_id_apply snglrTensorNerve _ _).symm)
  let y : (BManifold.MfldBarOver X) _⦋0⦌ := vertexOf (isDiscreteOver_bar x)
    (fun z => (s (idx z)).1) fun z => (category_vertices B).1 ((s (idx z)).2.trans
      ((hmem z.1).trans ((member_marked_eq ((congrArg ((BManifold.mfldTensorBar.toMfld B).app _)
        z.2).trans hx) (hidx z).symm (hpt _)).trans (hl _ _))).symm)
  have hy i z h (hz : (t.app _ z).1.2 = ptVertex F i) : y.lift (𝟙 _) z h = (s i).1 :=
    (lift_vertexOf (isDiscreteOver_bar x) _ _ z h).trans
      (congrArg (fun j => (s j).1) (ptVertex_injective F ((hidx _).trans hz)))
  refine ⟨y, ⟨(congrArg BManifold.Members.base hx).trans hx₀, hy⟩, fun y' ⟨hy₁, hy₂⟩ => ?_⟩
  have hb : y'.base = x := (toMfld_bijective B).1 ((hu _ ⟨hy₁, fun i h => ?_⟩).trans hx.symm)
  · refine vertex_ext (isDiscreteOver_bar x) hb rfl fun z h₁ h₂ => ?_
    obtain ⟨i, hi⟩ := hmark z (h₂.trans (Functor.map_id_apply _ _ _))
    exact (hy₂ i z h₁ hi.symm).trans (hy i z h₂ hi.symm).symm
  · obtain ⟨z, hz₁, hz₂⟩ := exists_pullback _ (nerveMap (CoherentNerve.underlying
      SnglrFamPt.forget)) y'.base (ComposableArrows.mk₀ (⟨F, i⟩ : SnglrFamPt))
      (CoherentNerve.ofNerve_app_injective SnglrFam _ (((fst_snd_eq _ _ y'.base).trans hy₁).trans
        ((forget_ptVertex F i).symm.trans (BManifold.forget_ofNerve _))))
    have hz : b.app _ z = (BManifold.mfldTensorBar B).map (𝟙 _) y'.base :=
      hz₁.trans (Functor.map_id_apply (BManifold.mfldTensorBar B) _ y'.base).symm
    have hm : (t.app _ z).1.2 = ptVertex F i :=
      congrArg ((CoherentNerve.ofNerve SnglrFamPt).app _) hz₂
    have hx' := congrArg ((BManifold.mfldTensorBar.toMfld B).app _) hz₁
    exact (member_marked_eq hx' hm h).symm.trans ((hmem z).symm.trans
      ((congrArg _ (y'.over (𝟙 _) z hz).symm).trans ((congrArg _ (hy₂ i z hz hm)).trans (s i).2)))

/-- An edge is an object of the slice over its end. -/
theorem exists_slice (e : W _⦋1⦌) :
    ∃ s : altSliceOver (Y := Δ[0]) (SSet.const (W.δ 0 e)) _⦋0⦌,
      (altSliceOver.forget _).app (op ⦋0⦌) s = W.δ 1 e := by
  refine ⟨⟨(snd _ _ ≫ SSet.yonedaEquiv.symm e, SSet.yonedaEquiv.symm (W.δ 1 e)), ?_, ?_⟩,
    Equiv.apply_symm_apply _ _⟩
  · ext d ⟨x, y⟩
    change W.map _ e = W.map _ (W.δ 1 e)
    refine Eq.trans ?_ (Functor.map_comp_apply W _ _ e)
    congr 3
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    obtain ⟨x⟩ := x
    change (0 : Fin 2) = Fin.succAbove 1 (x.toOrderHom a)
    rw [Subsingleton.elim (α := Fin 1) (x.toOrderHom a) 0]
    rfl
  · ext d ⟨x, y⟩
    change W.map _ e = W.map _ (W.δ 0 e)
    refine Eq.trans ?_ (Functor.map_comp_apply W _ _ e)
    congr 3

/-- **Example.** A manifold with an open embedding into `X` is an object of the barred
`Mfld(B)_{/X}`: an edge of the category of `B`-manifolds and open embeddings gives its start, over
its end. -/
theorem exists_familyBarOver (e : (BManifold.category B) _⦋1⦌) :
    ∃ y : (BManifold.MfldBarOver ((BManifold.category B).δ 0 e)) _⦋0⦌,
      ((BManifold.MfldBarOver.toMfldBar ((BManifold.category B).δ 0 e) ≫
          BManifold.mfldTensorBar.toMfld B).app _ y).base =
        famVertex ⟨1, fun _ => BManifold.space (B := B) ((Limits.pullback.snd _ _ :
          BManifold.category B ⟶ BManifold.mfld B).app _ ((BManifold.category B).δ 1 e))⟩ := by
  obtain ⟨s, hs⟩ := exists_slice e
  obtain ⟨y, ⟨hy, -⟩, -⟩ := existsUnique_familyBarOver ((BManifold.category B).δ 0 e) 1
    (fun _ => (Limits.pullback.snd _ _ : BManifold.category B ⟶ BManifold.mfld B).app _
      ((BManifold.category B).δ 1 e))
    fun _ => ⟨s, congrArg ((Limits.pullback.snd _ _ :
      BManifold.category B ⟶ BManifold.mfld B).app _) hs⟩
  exact ⟨y, hy⟩

/-- The member of a barred family for all basics. -/
theorem forget_member_bar {X : SnglrFam} {i : Fin X.card}
    {z : (BManifold.mfldTensorBarMarked allBasics) _⦋0⦌}
    (hi : (CoherentNerve.ofNerve SnglrFamPt).app _
      ((Limits.pullback.snd _ _ :
        BManifold.mfldTensorBarMarked allBasics ⟶ nerve SnglrFamPt).app _ z) = ptVertex X i) :
    (BManifold.forget allBasics).app _
      ((Limits.pullback.snd _ _ : BManifold.category allBasics ⟶ BManifold.mfld allBasics).app _
        ((BManifold.mfldTensorBarMarked.member allBasics).app _ z)) =
      snglrNerve.vertex (X.mem i) := by
  have h := ConcreteCategory.congr_hom (congr_app (Limits.pullback.lift_snd _ _ _ :
    BManifold.mfldTensorBarMarked.member allBasics ≫ Limits.pullback.snd _ _ = _) (op ⦋0⦌)) z
  exact (congrArg _ h).trans (forget_member_marked hi)

/-- In the barred operad over the point, too, the point twice is an object with no edge over the
fold to the point. -/
theorem diskBarOver_overlapping (P : (BManifold.category allBasics) _⦋0⦌)
    (hP : (BManifold.forget allBasics).app _ ((Limits.pullback.snd _ _ :
      BManifold.category allBasics ⟶ BManifold.mfld allBasics).app _ P) = snglrNerve.vertex pt) :
    ∃ y : (BManifold.MfldBarOver P) _⦋0⦌,
      y ∈ (BManifold.DiskBarOver P).obj (op ⦋0⦌) ∧
      ((BManifold.MfldBarOver.toMfldBar P ≫ BManifold.mfldTensorBar.toMfld _).app _ y).base =
        famVertex pair ∧
      ¬ ∃ e, (BManifold.MfldBarOver P).δ 1 e = y ∧
        ((BManifold.MfldBarOver.toMfldBar P ≫ BManifold.mfldTensorBar.toMfld _).app _
          ((BManifold.MfldBarOver P).δ 0 e)).base = famVertex (SnglrFam.single pt) ∧
        (BManifold.MfldBarOver.toMfldBar P ≫ BManifold.mfldTensorBar.proj _).app _ e =
          foldPair := by
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll pair
  obtain ⟨x, hx⟩ := (toMfld_bijective allBasics).2 x₀
  obtain ⟨s, hs⟩ := exists_slice_self P
  let y : (BManifold.MfldBarOver P) _⦋0⦌ := vertexOf (isDiscreteOver_bar x) (fun _ => s) fun z => by
    obtain ⟨c, hc⟩ := z
    obtain ⟨i, hi⟩ := exists_ptVertex pair _ ((BManifold.forget_ofNerve _).trans
      ((congrArg _ ((fst_snd_eq _ _ c).symm.trans (congrArg _ hc))).trans
        ((fst_snd_eq _ _ x).trans ((congrArg _ hx).trans hx₀))))
    refine hs.trans ((category_vertices _).1 ((forget_bijective _).1 ?_))
    exact hP.trans (forget_member_bar (X := pair) (i := i) hi.symm).symm
  let t : BManifold.MfldBarOver P ⟶ BManifold.mfldTensor allBasics ⊤ :=
    BManifold.MfldBarOver.toMfldBar P ≫ BManifold.mfldTensorBar.toMfld _
  refine ⟨y, ?_, (congrArg BManifold.Members.base hx).trans hx₀, ?_⟩
  · rw [BManifold.DiskBarOver, vertex_mem_fullSubcomplex_iff, Set.mem_preimage, mem_diskBar_iff]
    exact (mem_disk_allBasics ((congrArg BManifold.Members.base hx).trans hx₀)).2 fun _ => pt_isDisk
  · rintro ⟨e, h₁, h₀, hp⟩
    refine (mfldTensor_edges_over_fold x₀ hx₀).2 ⟨t.app _ e, ?_, ?_, hp⟩
    · exact (SSet.δ_naturality_apply t 1 e).symm.trans ((congrArg (t.app _) h₁).trans hx)
    · exact (congrArg BManifold.Members.base (SSet.δ_naturality_apply t 0 e)).symm.trans h₀

/-- In the barred operad, too, the circle over itself is no colour of the disks. -/
theorem circle_over_itself_bar (C : (BManifold.category allBasics) _⦋0⦌)
    (hC : (BManifold.forget allBasics).app _ ((Limits.pullback.snd _ _ :
      BManifold.category allBasics ⟶ BManifold.mfld allBasics).app _ C) =
        snglrNerve.vertex Conical.circle) :
    ∃ y : (BManifold.MfldBarOver C) _⦋0⦌,
      ((BManifold.MfldBarOver.toMfldBar C ≫ BManifold.mfldTensorBar.toMfld _).app _ y).base =
        famVertex (SnglrFam.single Conical.circle) ∧
      y ∉ (BManifold.DiskBarOver C).obj (op ⦋0⦌) := by
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single Conical.circle)
  obtain ⟨x, hx⟩ := (toMfld_bijective allBasics).2 x₀
  obtain ⟨s, hs⟩ := exists_slice_self C
  let y : (BManifold.MfldBarOver C) _⦋0⦌ :=
    vertexOf (isDiscreteOver_bar x) (fun _ => s) fun z => by
      obtain ⟨c, hc⟩ := z
      obtain ⟨i, hi⟩ := exists_ptVertex _ _ ((BManifold.forget_ofNerve _).trans
        ((congrArg _ ((fst_snd_eq _ _ c).symm.trans (congrArg _ hc))).trans
          ((fst_snd_eq _ _ x).trans ((congrArg _ hx).trans hx₀))))
      refine hs.trans ((category_vertices _).1 ((forget_bijective _).1 ?_))
      exact hC.trans
        (forget_member_bar (X := SnglrFam.single Conical.circle) (i := i) hi.symm).symm
  let t : BManifold.MfldBarOver C ⟶ BManifold.mfldTensor allBasics ⊤ :=
    BManifold.MfldBarOver.toMfldBar C ≫ BManifold.mfldTensorBar.toMfld _
  have hy : (t.app _ y).base = famVertex (SnglrFam.single Conical.circle) :=
    (congrArg BManifold.Members.base hx).trans hx₀
  refine ⟨y, hy, fun h => disk_examples.2.2.2.2 (t.app _ y) hy ?_⟩
  rw [BManifold.DiskBarOver, vertex_mem_fullSubcomplex_iff, Set.mem_preimage, mem_diskBar_iff] at h
  exact h

/-- In the barred operad, too, no family of a point lies over the empty manifold. -/
theorem no_colour_over_empty_bar (Z : (BManifold.category allBasics) _⦋0⦌)
    (hZ : (BManifold.forget allBasics).app _ ((Limits.pullback.snd _ _ :
      BManifold.category allBasics ⟶ BManifold.mfld allBasics).app _ Z) =
        snglrNerve.vertex Conical.emptySpace) :
    ¬ ∃ y : (BManifold.MfldBarOver Z) _⦋0⦌,
      ((BManifold.MfldBarOver.toMfldBar Z ≫ BManifold.mfldTensorBar.toMfld _).app _ y).base =
        famVertex (SnglrFam.single pt) := by
  rintro ⟨y, hy⟩
  let X := SnglrFam.single pt
  let i : Fin X.card := (0 : Fin 1)
  let P : SnglrFamPt := ⟨X, i⟩
  let x := (BManifold.MfldBarOver.toMfldBar Z).app _ y
  have h' : (Limits.pullback.fst _ _ : BManifold.mfldTensorBar allBasics ⟶ nerve SnglrFam).app _ x =
      (nerveMap (CoherentNerve.underlying SnglrFamPt.forget)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ P) := by
    refine CoherentNerve.ofNerve_app_injective SnglrFam _ ?_
    exact ((fst_snd_eq _ _ x).trans hy).trans
      ((forget_ptVertex X i).symm.trans (BManifold.forget_ofNerve _))
  obtain ⟨c, hc₁, hc₂⟩ := exists_pullback _ _ x _ h'
  have hc : (Limits.pullback.fst _ _ : BManifold.mfldTensorBarMarked allBasics ⟶
      BManifold.mfldTensorBar allBasics).app _ c =
      (BManifold.mfldTensorBar allBasics).map (𝟙 _) y.base :=
    hc₁.trans (Functor.map_id_apply (BManifold.mfldTensorBar allBasics) _ y.base).symm
  let s := y.lift (𝟙 _) c hc
  have hs : (altSliceOver.forget _).app _ s =
      (BManifold.mfldTensorBarMarked.member allBasics).app _ c := y.over _ c hc
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_slice s
  let sn : BManifold.category allBasics ⟶ BManifold.mfld allBasics := Limits.pullback.snd _ _
  refine no_edge_pt_empty (sn.app _ e) ?_ ?_
  · rw [← SSet.δ_naturality_apply sn 1 e, h₁, hs]
    exact forget_member_bar (X := X) (i := i) (congrArg _ hc₂)
  · rw [← SSet.δ_naturality_apply sn 0 e, h₀]
    exact hZ

/-! ### An algebra: nonemptiness -/

/-- An empty manifold whose stratum poset is a point. -/
def nothing : SnglrInfty :=
  Conical.finiteSet PEmpty

instance : IsEmpty nothing.space.carrier := inferInstanceAs (IsEmpty PEmpty)

/-- An empty manifold embeds in the empty one. -/
def emptyEmb (U : SnglrInfty) [IsEmpty U.space.carrier] : U ⟶ nothing :=
  ⟨fun z => isEmptyElim (α := U.space.carrier) z.2, Supplements.isOpenEmbeddingFamily_iff.2
    ⟨.of_continuous_injective_isOpenMap continuous_of_discreteTopology
        (fun a => isEmptyElim (α := U.space.carrier) a.2)
        (fun s _ => (Set.eq_empty_of_isEmpty (α := (Fin 0 → ℝ) × nothing.space.carrier)
          (_ '' s)).symm ▸ isOpen_empty),
      fun z => isEmptyElim (α := U.space.carrier) z.2,
      fun φ _ _ _ _ _ => isEmptyElim (α := U.space.carrier) (φ.map (0, OpenCone.apex)),
      fun _ _ ψ _ => isEmptyElim (α := PEmpty.{1}) (ψ.map (0, OpenCone.apex))⟩⟩

/-- An embedding into the target or, when that is left out, into the empty manifold. -/
def embTo {U V : SnglrInfty} (P : Prop) [Decidable P] (f : U ⟶ V)
    (he : ¬ P → IsEmpty U.space.carrier) : U ⟶ if P then V else nothing :=
  if hP : P then f ≫ eqToHom (if_pos hP).symm
  else haveI := he hP; emptyEmb U ≫ eqToHom (if_neg hP).symm

theorem disjoint_embTo {U U' V : SnglrInfty} (P : Prop) [Decidable P] (f : U ⟶ V) (f' : U' ⟶ V)
    (he : ¬ P → IsEmpty U.space.carrier) (he' : ¬ P → IsEmpty U'.space.carrier)
    (t : Fin 0 → ℝ)
    (h : Disjoint (Set.range fun x => f.1 (t, x)) (Set.range fun x => f'.1 (t, x))) :
    Disjoint (Set.range fun x => (embTo P f he).1 (t, x))
      (Set.range fun x => (embTo P f' he').1 (t, x)) := by
  by_cases hP : P
  · unfold embTo
    rw [dif_pos hP, dif_pos hP]
    have key : ∀ (W : SnglrInfty) (q : V = W),
        Disjoint (Set.range fun x => (f ≫ eqToHom q).1 (t, x))
          (Set.range fun x => (f' ≫ eqToHom q).1 (t, x)) := by
      rintro W rfl
      simpa using h
    exact key _ _
  · have := he hP
    rw [Set.range_eq_empty]
    exact Set.empty_disjoint _

/-- The families of truth values of being nonempty. -/
def supp : SnglrFam ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => Nonempty (X.mem i).space.carrier
  map f := ⟨f.index, fun a b h ⟨x⟩ => ⟨(f.map a b h).1 ((0 : Fin 0 → ℝ), x)⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem isConstantOnEdges_supp : CoherentNerve.IsConstantOnEdges supp :=
  fun _ _ _ => Subtype.ext rfl

/-- Nonemptiness on families of manifolds. -/
def suppMap : snglrTensorNerve ⟶ nerve PropFam.{1} where
  app d := TypeCat.ofHom fun S => CoherentNerve.toNerveApp isConstantOnEdges_supp d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_supp θ.unop S

/-- The algebra of nonemptiness on disks. -/
def suppAlgebra : (BManifold.Disk allBasics ⊤ : SSet.{1}) ⟶ nerve PropFam.{1} :=
  (BManifold.Disk allBasics ⊤).ι ≫ BManifold.alongMembers.toBase _ _ _ ≫ suppMap

theorem suppAlgebra_proj : suppAlgebra ≫ PropFam.proj = BManifold.Disk.proj allBasics ⊤ :=
  rfl

theorem nothing_isDisk : ∃ M ∈ BManifold.IsDisk allBasics, M.space = nothing.space := by
  obtain ⟨M, hM⟩ := exists_allBasics_space nothing
  have : IsEmpty M.space.carrier := by rw [hM]; infer_instance
  exact ⟨M, ⟨PEmpty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, Set.ext fun x => isEmptyElim (α := M.space.carrier) x⟩, hM⟩

/-- Nonemptiness is symmetric monoidal: at the end of a coCartesian edge no member with a point
comes from empty members alone. -/
theorem isSymMonFunctor_suppAlgebra :
    IsSymMonFunctor (BManifold.Disk.proj allBasics ⊤) PropFam.proj suppAlgebra := by
  classical
  refine ⟨suppAlgebra_proj, fun e he => ?_⟩
  let b := BManifold.toFamilies allBasics
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : SnglrFam) (f : X ⟶ Y), b.app _ e.1 = famEdge f :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  have hA : suppAlgebra.app _ e = ComposableArrows.mk₁ (supp.map f) :=
    (congrArg (suppMap.app _) hf).trans (CoherentNerve.toNerveApp_ofNerve_mk₁ _ f)
  rw [hA]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  by_contra hno
  let P (c : Fin Y.card) : Prop := ∃ a, f.index a = some c ∧ Nonempty (X.mem a).space.carrier
  let Z : SnglrFam := ⟨Y.card, fun c => if P c then Y.mem c else nothing⟩
  have hemp : ∀ a c, f.index a = some c → ¬ P c → IsEmpty (X.mem a).space.carrier :=
    fun a c h hP => not_nonempty_iff.1 fun hne => hP ⟨a, h, hne⟩
  let g : X ⟶ Z :=
    ⟨⟨f.index, fun a c h => embTo (P c) (f.map a c h) (hemp a c h)⟩, fun a a' c h h' hne t =>
      disjoint_embTo (P c) _ _ _ _ t (f.disjoint a a' c h h' hne t)⟩
  obtain ⟨u, hu⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 (famEdge g)
  have hY : ∀ c, ∃ M ∈ BManifold.IsDisk allBasics, M.space = (Y.mem c).space := by
    refine (mem_disk_allBasics ?_).1 (((BManifold.Disk allBasics ⊤ : SSet.{1}).δ 0 e).2)
    exact (SSet.δ_naturality_apply b 0 e.1).trans ((congrArg _ hf).trans (δ_famEdge f).2)
  have hu₁ : (BManifold.mfldTensor allBasics ⊤).δ 1 u =
      ((BManifold.Disk allBasics ⊤ : SSet.{1}).δ 1 e).1 :=
    (mfldTensor_allBasics (op ⦋0⦌)).1 (((SSet.δ_naturality_apply b 1 u).trans
      ((congrArg _ hu).trans (δ_famEdge g).1)).trans ((SSet.δ_naturality_apply b 1 e.1).trans
        ((congrArg _ hf).trans (δ_famEdge f).1)).symm)
  have hu₀ : (BManifold.mfldTensor allBasics ⊤).δ 0 u ∈
      (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) := by
    refine (mem_disk_allBasics ((SSet.δ_naturality_apply b 0 u).trans
      ((congrArg _ hu).trans (δ_famEdge g).2))).2 fun c => ?_
    by_cases hc : P c
    · obtain ⟨M, hM, hs⟩ := hY c
      exact ⟨M, hM, hs.trans (congrArg SnglrInfty.space (if_pos hc).symm)⟩
    · obtain ⟨M, hM, hs⟩ := nothing_isDisk
      exact ⟨M, hM, hs.trans (congrArg SnglrInfty.space (if_neg hc).symm)⟩
  have humem : u ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋1⦌) := fun v => by
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases i
    · have hx := ((BManifold.Disk allBasics ⊤ : SSet.{1}).δ 1 e).2
      rw [← hu₁, BManifold.Disk, vertex_mem_fullSubcomplex_iff] at hx
      exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfldTensor allBasics ⊤).map w.op u ∈
        BManifold.diskFamilies allBasics ⊤) (by ext i; fin_cases i; rfl)).mpr hx
    · have hx := hu₀
      rw [BManifold.Disk, vertex_mem_fullSubcomplex_iff] at hx
      exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfldTensor allBasics ⊤).map w.op u ∈
        BManifold.diskFamilies allBasics ⊤) (by ext i; fin_cases i; rfl)).mpr hx
  let α : FinPtd.of.{1} X.card ⟶ FinPtd.of Y.card := f.index
  let τ : NFin.{1} _⦋2⦌ := ComposableArrows.mk₂ α (𝟙 _)
  have hpe : (BManifold.Disk.proj allBasics ⊤).app _ e = ComposableArrows.mk₁ α :=
    (congrArg (snglrTensorNerve.proj.app _) hf).trans (proj_famEdge f)
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex ⟨u, humem⟩ (Subtype.ext hu₁) τ
    ((nerve.δ₂_mk₂_eq _ _).trans hpe.symm) (by
      refine (nerve.δ₁_mk₂_eq _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (snglrTensorNerve.proj.app _) hu).trans (proj_famEdge g)).symm
      exact congrArg ComposableArrows.mk₁ (Category.comp_id α))
  let d := (snglrTensorNerve).δ 0 (b.app _ σ.1)
  have hd₁ : snglrTensorNerve.δ 1 d = famVertex Y := by
    refine ((SSet.δ_comp_δ_apply (S := snglrTensorNerve) (i := (0 : Fin 2)) (j := 1) (by decide)
      (b.app _ σ.1)).symm.trans (congrArg _ ?_)).trans (δ_famEdge f).2
    exact ((SSet.δ_naturality_apply b 2 σ.1).symm.trans
      (congrArg (fun w => b.app _ w.1) h₂)).trans hf
  have hd₀ : snglrTensorNerve.δ 0 d = famVertex Z := by
    refine ((SSet.δ_comp_δ_apply (S := snglrTensorNerve) (i := (0 : Fin 2)) (j := 0) le_rfl
      (b.app _ σ.1)).symm.trans (congrArg _ ?_)).trans (δ_famEdge g).2
    exact ((SSet.δ_naturality_apply b 1 σ.1).symm.trans
      (congrArg (fun w => b.app _ w.1) h₁)).trans hu
  obtain ⟨h, hh⟩ := exists_hom_of_edge hd₁ hd₀
  have hidx : h.index = some := by
    have h' : ComposableArrows.mk₁ (show FinPtd.of.{1} Y.card ⟶ FinPtd.of Z.card from h.index) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} Y.card)) := by
      refine (proj_famEdge h).symm.trans ((congrArg (snglrTensorNerve.proj.app _) hh.symm).trans ?_)
      refine (SSet.δ_naturality_apply snglrTensorNerve.proj 0 _).trans ?_
      exact (congrArg (NFin.{1}.δ 0) hσ).trans (nerve.δ₀_mk₂_eq _ _)
    obtain ⟨_, _, h''⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h'
    simp only [eqToHom_refl, Category.comp_id] at h''
    exact h''
  obtain ⟨y⟩ := (hj : Nonempty (Y.mem j).space.carrier)
  have hz : IsEmpty (if P j then Y.mem j else nothing).space.carrier := by
    rw [if_neg (show ¬ P j from hno)]
    infer_instance
  exact hz.elim ((h.map j j (congrFun hidx j)).1 ((0 : Fin 0 → ℝ), y))

/-! ### Factorization homology -/

/-- The functor to truth values with every member false. -/
def falseFunctor : FinPtd.{1} ⥤ PropFam.{1} where
  obj n := PropFam.of fun _ : Fin n.card => False
  map f := ⟨f, fun _ _ _ h => h⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The constant family of false values, over pointed finite sets. -/
def allFalse {K : SSet.{1}} (p : K ⟶ NFin.{1}) : K ⟶ nerve PropFam.{1} :=
  p ≫ nerveMap falseFunctor

theorem isSymMonFunctor_allFalse {K : SSet.{1}} (p : K ⟶ NFin.{1}) :
    IsSymMonFunctor p PropFam.proj (allFalse p) := by
  refine ⟨rfl, fun e _ => ?_⟩
  obtain ⟨n, m, α, hα⟩ := ComposableArrows.mk₁_surjective (p.app _ e)
  change IsCoCartesianEdge PropFam.proj ((nerveMap falseFunctor).app _ (p.app _ e))
  rw [hα, nerveMap_app_mk₁ falseFunctor α]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun _ h => h.elim

/-- The constant functor at the false algebra. -/
def constFalse : (⟨(FunTensor (BManifold.Disk.proj allBasics ⊤) PropFam.proj : SSet.{1}),
      inferInstance⟩ : SSet.QCat.{1}) ⟶
    (⟨(FunTensor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj : SSet.{1}),
      inferInstance⟩ : SSet.QCat.{1}) :=
  ObjectProperty.homMk (SSet.const ⟨homVertexEquiv _ _ (allFalse _),
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 (isSymMonFunctor_allFalse _)⟩)

/-- Along the components of a transformation of algebras truth can only grow, so a functor
sending nonemptiness to false is no left adjoint to restriction: factorization homology is not
an arbitrary functor. -/
theorem not_factorizationHomology_constFalse :
    ¬ BManifold.factorizationHomology allBasics PropFam.proj constFalse := by
  rintro ⟨R, hR, ⟨adj⟩⟩
  have hT : FunTensor (BManifold.Disk.proj allBasics ⊤) (PropFam.proj : _ ⟶ NFin.{1}) ≤
      PropFam.overMaps (BManifold.Disk.proj allBasics ⊤) := inf_le_left
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
  let d : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
  have hd : PropFam.valOf suppAlgebra d 0 := by
    have h : PropFam.valOf suppMap (famVertex (SnglrFam.single pt)) 0 :=
      ⟨Nat.one_pos, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩
    rw [← hx₀] at h
    exact h
  obtain ⟨_, h⟩ := (PropFam.valAt_restriction _ hR _ d 0).1 (PropFam.valAt_unit hT adj
    ⟨homVertexEquiv _ (nerve PropFam.{1}) suppAlgebra,
      (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 isSymMonFunctor_suppAlgebra⟩ hd)
  exact h

/-- Having infinitely many isolated points is a symmetric monoidal functor on manifolds. -/
theorem isSymMonFunctor_manyIsolated :
    IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj
      (BManifold.toFamilies allBasics ≫ manyIsolated) := by
  refine ⟨rfl, fun e he => isCoCartesianEdge_manyIsolated ?_⟩
  have : IsIso (BManifold.toFamilies allBasics) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 (mfldTensor_allBasics d)
  intro n σ₀ τ hσ hedge
  have hinv : ∀ z, (inv (BManifold.toFamilies allBasics)).app (op ⦋1⦌)
      ((BManifold.toFamilies allBasics).app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id (BManifold.toFamilies allBasics)) _) z
  have hσ' : (σ₀ ≫ inv (BManifold.toFamilies allBasics)) ≫
      BManifold.mfldTensor.proj allBasics ⊤ = Λ[n + 2, 0].ι ≫ τ := by
    rw [← hσ, Category.assoc]
    exact congrArg (fun φ => σ₀ ≫ φ)
      (IsIso.inv_hom_id_assoc (BManifold.toFamilies allBasics) snglrTensorNerve.proj)
  obtain ⟨s, hs, hs'⟩ := he n (σ₀ ≫ inv (BManifold.toFamilies allBasics)) τ hσ'
    ((congrArg ((inv (BManifold.toFamilies allBasics)).app _) hedge).trans (hinv e))
  refine ⟨s ≫ BManifold.toFamilies allBasics, ?_, ?_⟩
  · rw [reassoc_of% hs, IsIso.inv_hom_id, Category.comp_id]
  · exact (Category.assoc _ _ _).trans hs'

/-- It is false on every family of disks and true at the natural numbers. -/
theorem manyIsolated_disk_naturals :
    (∀ (z : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌) a,
      ¬ PropFam.valOf (BManifold.toFamilies allBasics ≫ manyIsolated) z.1 a) ∧
    ∃ x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌,
      x.base = famVertex (SnglrFam.single Conical.naturals) ∧
      PropFam.valOf (BManifold.toFamilies allBasics ≫ manyIsolated) x 0 := by
  refine ⟨fun z a ⟨ha, hinf⟩ => ?_, ?_⟩
  · obtain ⟨M, hM, hs⟩ :=
      BManifold.exists_isDisk_of_mem_diskFamilies (BManifold.base_eq_famVertex z.1)
        ((vertex_mem_fullSubcomplex_iff _).1 z.2) ⟨a, ha⟩
    unfold BManifold.IsDisk at hM
    rw [Set.mem_ofPred_eq, hs] at hM
    obtain ⟨ι, _, U, f, hU, -, hcov⟩ := hM
    exact hinf (finite_isolatedPoints_of_cover U f hU hcov)
  · obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single Conical.naturals)
    refine ⟨x, hx, ?_⟩
    have key : PropFam.valOf manyIsolated (famVertex (SnglrFam.single Conical.naturals)) 0 :=
      ⟨Nat.one_pos, infinite_isolatedPoints_naturals⟩
    rw [← hx] at key
    exact key

/-- Factorization homology with values in truth values exists for every category of basics.  It is
true at a member exactly when a disk on which the algebra is true maps to that member: the colimit
over the disks is a disjunction. -/
theorem exists_factorizationHomology_disks (B : CategoryOfBasics) :
    ∃ G, BManifold.factorizationHomology B PropFam.proj G ∧
      ∀ (A : (FunTensor (BManifold.Disk.proj B ⊤) PropFam.proj : SSet.{1}) _⦋0⦌) y c,
        PropFam.valAt (G.hom.app _ A).1 y c ↔
          ∃ (d : (BManifold.Disk B ⊤ : SSet.{1}) _⦋0⦌)
            (e : (BManifold.mfldTensor B ⊤) _⦋1⦌) (a : ℕ),
            (BManifold.mfldTensor B ⊤).δ 1 e = d ∧ (BManifold.mfldTensor B ⊤).δ 0 e = y ∧
            PropFam.Sends ((BManifold.mfldTensor.proj B ⊤).app _ e) 0 1 a c ∧
            PropFam.valAt A.1 d a :=
  let ⟨G, hG, hval, _⟩ := BManifold.exists_factorizationHomology_propFam B
  ⟨G, hG, hval⟩

/-- It restricts to the algebra, in every degree. -/
theorem exists_factorizationHomology_restricts (B : CategoryOfBasics) :
    ∃ G, BManifold.factorizationHomology B PropFam.proj G ∧
      G.hom ≫ (FunTensor (BManifold.mfldTensor.proj B ⊤) PropFam.proj).ι ≫
          (MonoidalClosed.pre (BManifold.Disk B ⊤).ι).app (nerve PropFam.{1}) =
        (FunTensor (BManifold.Disk.proj B ⊤) PropFam.proj).ι :=
  let ⟨G, hG, _, hres⟩ := BManifold.exists_factorizationHomology_propFam B
  ⟨G, hG, hres⟩

/-- The algebras are the maps over pointed finite sets taking the given edges to coCartesian
ones. -/
theorem mem_algebras {K V : SSet.{1}} (q : V ⟶ NFin.{1}) (p : K ⟶ NFin.{1}) (S : Set (K _⦋1⦌))
    (F : K ⟶ V) (hF : F ≫ q = p) (hS : ∀ e ∈ S, IsCoCartesianEdge q (F.app _ e)) :
    homVertexEquiv K V F ∈ (BManifold.algebras q p S).obj (op ⦋0⦌) := by
  refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  · rw [vertex_mem_fibre_iff, SymmetricMonoidalSanity.ihom_map_homVertexEquiv, hF]
  · change ∀ e ∈ S, IsCoCartesianEdge q (((homVertexEquiv K V).symm (homVertexEquiv K V F)).app _ e)
    rwa [Equiv.symm_apply_apply]

/-- The point over itself, as a colour. -/
theorem exists_colour_self (P : BManifold allBasics)
    (hP : (BManifold.forget allBasics).app _ P = snglrNerve.vertex pt) :
    ∃ y : (BManifold.DiskOver P : SSet.{1}) _⦋0⦌,
      ((BManifold.MfldOver.toMfld P).app _ y.1).base = famVertex (SnglrFam.single pt) := by
  obtain ⟨x, hx, -⟩ := exists_famAll (SnglrFam.single pt)
  have hd : IsDiscreteOver (BManifold.marked.forget snglrMarkedNerve.forget
      snglrMarkedNerve.member (BManifold.forgetOn allBasics ⊤)) x :=
    isDiscreteOver_marked (hx ▸ isDiscreteOver_famVertex _)
  obtain ⟨s, hs⟩ := exists_slice_self P
  let y : (BManifold.MfldOver P) _⦋0⦌ := vertexOf hd (fun _ => s) fun z => by
    obtain ⟨⟨⟨x', v⟩, hv⟩, hx'⟩ := z
    obtain rfl : x' = x := hx'
    obtain ⟨i, rfl⟩ := exists_ptVertex _ v (hv.trans hx)
    refine hs.trans ((forget_bijective _).1 ?_)
    exact hP.trans (forget_member_marked (X := SnglrFam.single pt) (i := i) rfl).symm
  refine ⟨⟨y, ?_⟩, hx⟩
  rw [BManifold.DiskOver, vertex_mem_fullSubcomplex_iff]
  exact (vertex_mem_fullSubcomplex_iff _).1 ((mem_disk_allBasics hx).2 fun _ => pt_isDisk)

/-- The constant functor at the false algebra over `X`. -/
def constFalseOver (X : BManifold allBasics) :
    (⟨(BManifold.algebras (PropFam.proj : _ ⟶ NFin.{1}) (BManifold.DiskOver.proj X)
        {e | BManifold.DiskOver.IsPreCoCartesian X e} : SSet.{1}),
      inferInstance⟩ : SSet.QCat.{1}) ⟶
    (⟨(BManifold.algebras (PropFam.proj : _ ⟶ NFin.{1}) (BManifold.MfldOver.proj X)
        {e | BManifold.MfldOver.IsPreCoCartesian X e} : SSet.{1}),
      inferInstance⟩ : SSet.QCat.{1}) :=
  ObjectProperty.homMk (SSet.const ⟨homVertexEquiv _ _ (allFalse _),
    mem_algebras _ _ _ _ (isSymMonFunctor_allFalse _).1 fun e _ => by
      obtain ⟨n, m, α, hα⟩ :=
        ComposableArrows.mk₁_surjective ((BManifold.MfldOver.proj X).app _ e)
      change IsCoCartesianEdge PropFam.proj
        ((nerveMap falseFunctor).app _ ((BManifold.MfldOver.proj X).app _ e))
      rw [hα, nerveMap_app_mk₁ falseFunctor α]
      exact PropFam.isCoCartesianEdge_of_forall_mem _ fun _ h => h.elim⟩)

/-- Over the point, too, the constant functor at false is no factorization homology. -/
theorem not_relFactorizationHomology_constFalse (P : BManifold allBasics)
    (hP : (BManifold.forget allBasics).app _ P = snglrNerve.vertex pt) :
    ¬ BManifold.relFactorizationHomology P PropFam.proj (constFalseOver P) := by
  rintro ⟨R, hR, ⟨adj⟩⟩
  have hT : BManifold.algebras (PropFam.proj : _ ⟶ NFin.{1}) (BManifold.DiskOver.proj P)
      {e | BManifold.DiskOver.IsPreCoCartesian P e} ≤
        PropFam.overMaps (BManifold.DiskOver.proj P) := inf_le_left
  obtain ⟨y, hy⟩ := exists_colour_self P hP
  let a : (BManifold.DiskOver P : SSet.{1}) ⟶ nerve PropFam.{1} :=
    BManifold.DiskOver.toDisk P ≫ suppAlgebra
  have ha : PropFam.valOf a y 0 := by
    have h : PropFam.valOf suppMap (famVertex (SnglrFam.single pt)) 0 :=
      ⟨Nat.one_pos, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩
    rw [← hy] at h
    exact h
  obtain ⟨_, h⟩ := (PropFam.valAt_restriction _ hR _ y 0).1 (PropFam.valAt_unit hT adj
    ⟨homVertexEquiv _ (nerve PropFam.{1}) a,
      mem_algebras _ _ _ _ rfl fun e he => isSymMonFunctor_suppAlgebra.2 _ he⟩ ha)
  exact h

/-- Relative factorization homology with values in truth values exists over every manifold.  It is
true at a member exactly when a disk over the manifold on which the algebra is true maps to that
member. -/
theorem exists_relFactorizationHomology_disks {B : CategoryOfBasics} (X : BManifold B) :
    ∃ G, BManifold.relFactorizationHomology X PropFam.proj G ∧
      ∀ (A : (BManifold.algebras PropFam.proj (BManifold.DiskOver.proj X)
          {e | BManifold.DiskOver.IsPreCoCartesian X e} : SSet.{1}) _⦋0⦌) y c,
        PropFam.valAt (G.hom.app _ A).1 y c ↔
          ∃ (d : (BManifold.DiskOver X : SSet.{1}) _⦋0⦌)
            (e : (BManifold.MfldOver X) _⦋1⦌) (a : ℕ),
            (BManifold.MfldOver X).δ 1 e = d ∧ (BManifold.MfldOver X).δ 0 e = y ∧
            PropFam.Sends ((BManifold.MfldOver.proj X).app _ e) 0 1 a c ∧
            PropFam.valAt A.1 d a :=
  let ⟨G, hG, hval, _⟩ := BManifold.exists_relFactorizationHomology_propFam X
  ⟨G, hG, hval⟩

/-- It is true at a member exactly when a basic over the manifold on which the algebra is true maps
to that member.  So an algebra is true at a disjoint union only if it is true at a part: having two
isolated points is none over the space of two points, though it is a map over pointed finite
sets. -/
theorem exists_relFactorizationHomology_basics {B : CategoryOfBasics} (X : BManifold B) :
    ∃ G, BManifold.relFactorizationHomology X PropFam.proj G ∧
      ∀ (A : (BManifold.algebras PropFam.proj (BManifold.DiskOver.proj X)
          {e | BManifold.DiskOver.IsPreCoCartesian X e} : SSet.{1}) _⦋0⦌) y c,
        PropFam.valAt (G.hom.app _ A).1 y c ↔
          ∃ (d : (BManifold.DiskOver X : SSet.{1}) _⦋0⦌) (U : SnglrFam)
            (e : (BManifold.MfldOver X) _⦋1⦌) (a : ℕ),
            ((BManifold.MfldOver.toMfld X).app _ d.1).base = famVertex U ∧
            (∀ i, (U.mem i).space.IsBasic) ∧
            (BManifold.MfldOver X).δ 1 e = d ∧ (BManifold.MfldOver X).δ 0 e = y ∧
            PropFam.Sends ((BManifold.MfldOver.proj X).app _ e) 0 1 a c ∧
            PropFam.valAt A.1 d a := by
  obtain ⟨G, hG, hval, _⟩ := BManifold.exists_relFactorizationHomology_propFam X
  refine ⟨G, hG, fun A y c => (hval A y c).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨d, e, a, h₁, h₀, hs, hv, hb⟩ := BManifold.exists_basics_of_reach_over X A h
    exact ⟨d, _, e, a, BManifold.base_eq_famVertex _, hb, h₁, h₀, hs, hv⟩
  · obtain ⟨d, _, e, a, -, -, h₁, h₀, hs, hv⟩ := h
    exact ⟨d, e, a, h₁, h₀, hs, hv⟩

/-- It restricts to the algebra on the disks over the manifold, in every degree. -/
theorem exists_relFactorizationHomology_restricts {B : CategoryOfBasics} (X : BManifold B) :
    ∃ G, BManifold.relFactorizationHomology X PropFam.proj G ∧
      G.hom ≫ (BManifold.algebras PropFam.proj (BManifold.MfldOver.proj X)
          {e | BManifold.MfldOver.IsPreCoCartesian X e}).ι ≫
          (MonoidalClosed.pre (BManifold.DiskOver X).ι).app (nerve PropFam.{1}) =
        (BManifold.algebras PropFam.proj (BManifold.DiskOver.proj X)
          {e | BManifold.DiskOver.IsPreCoCartesian X e}).ι :=
  let ⟨G, hG, _, hres⟩ := BManifold.exists_relFactorizationHomology_propFam X
  ⟨G, hG, hres⟩

/-! ### The point as target -/

/-- A fibre of the identity has one simplex in each degree. -/
theorem subsingleton_fibre_map_id {K : SSet.{1}} (p : K ⟶ NFin.{1}) {d : SimplexCategoryᵒᵖ}
    {x y : ((ihom K).obj NFin.{1}).obj d}
    (hx : x ∈ (fibre ((ihom K).map (𝟙 NFin.{1})) (homVertexEquiv K NFin.{1} p)).obj d)
    (hy : y ∈ (fibre ((ihom K).map (𝟙 NFin.{1})) (homVertexEquiv K NFin.{1} p)).obj d) :
    x = y := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨η, hη⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
  refine hθ.symm.trans (Eq.trans ?_ hη)
  exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => ((ihom K).obj NFin.{1}).map ψ.op _)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))

/-- Two maps into a simplicial set with one simplex in each degree are equal. -/
theorem hom_eq {K L : SSet.{1}} (h : ∀ d (x y : L.obj d), x = y) (f g : K ⟶ L) : f = g :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => h d _ _)

/-- Functors between ∞-categories with one simplex in each degree are adjoint. -/
def pointAdjunction {C D : SSet.QCat.{1}} (hC : ∀ d (x y : C.obj.obj d), x = y)
    (hD : ∀ d (x y : D.obj.obj d), x = y) (F : C ⟶ D) (G : D ⟶ C) : InfinityCat.Adjunction F G where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := hom_eq hC _ _
  ι₁_unit := hom_eq hC _ _
  ι₀_counit := hom_eq hD _ _
  ι₁_counit := hom_eq hD _ _
  left_triangle := ⟨fst _ _ ≫ F.hom, hom_eq hD _ _, hom_eq hD _ _, hom_eq hD _ _⟩
  right_triangle := ⟨fst _ _ ≫ G.hom, hom_eq hC _ _, hom_eq hC _ _, hom_eq hC _ _⟩

/-- With the point as target factorization homology exists, for every category of basics. -/
theorem exists_factorizationHomology (B : CategoryOfBasics) :
    ∃ G, BManifold.factorizationHomology B (𝟙 NFin.{1}) G := by
  have h : ∀ {K : SSet.{1}} (p : K ⟶ NFin.{1}) d
      (x y : (FunTensor p (𝟙 NFin.{1}) : SSet.{1}).obj d), x = y := fun p d x y =>
    Subtype.ext (subsingleton_fibre_map_id p x.2.1 y.2.1)
  have hc : ∀ {K : SSet.{1}} (p : K ⟶ NFin.{1}),
      homVertexEquiv K NFin.{1} p ∈ (FunTensor p (𝟙 NFin.{1})).obj (op ⦋0⦌) := fun p =>
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
      ⟨Category.comp_id p, fun e _ => InfinityCat.isCoCartesianEdge_id _⟩
  refine ⟨ObjectProperty.homMk (SSet.const ⟨_, hc _⟩), ObjectProperty.homMk
    (SSet.const ⟨_, hc _⟩), ?_, ⟨pointAdjunction (h _) (h _) _ _⟩⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine subsingleton_fibre_map_id (BManifold.Disk.proj B ⊤) ?_ ?_
  · exact ((SSet.const ⟨_, hc _⟩ :
      _ ⟶ (FunTensor (BManifold.Disk.proj B ⊤) (𝟙 NFin.{1}) : SSet.{1})).app d z).2.1
  · rw [CategoryTheory.Functor.map_id]
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2.1
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨θ, ?_⟩
    refine Eq.trans ?_
      (congrArg (((MonoidalClosed.pre (BManifold.Disk B ⊤).ι).app NFin.{1}).app d) hθ)
    exact ((NatTrans.naturality_apply ((MonoidalClosed.pre (BManifold.Disk B ⊤).ι).app NFin.{1})
      θ.op (homVertexEquiv _ NFin.{1} (BManifold.mfldTensor.proj B ⊤))).trans rfl).symm

/-! ### Empty manifolds and identical sides -/

/-- A nonempty singular manifold has a Euclidean space embedded in it: a chart with link of least
rank has an empty link. -/
theorem exists_euclidean_hom (X : SnglrInfty) (x : X.space.carrier) :
    ∃ n, Nonempty (Quiver.Hom (V := SnglrInfty) (Conical.euclidean n) X) := by
  obtain ⟨τ, hτ, hmin⟩ := (InvImage.wf (fun φ : BasicChart ConicallySmoothStructure
    X.space.toStratifiedSpace => φ.str.1) wellFounded_lt).has_min X.space.charts
      (let ⟨φ, hφ, _⟩ := X.space.str.exists_mem_range_map x; ⟨φ, hφ⟩)
  have : IsEmpty τ.link.carrier := by
    refine ⟨fun z => ?_⟩
    obtain ⟨η, hη, v, -⟩ := τ.str.exists_locus_chart z
    obtain ⟨χ, hχ, hr, -⟩ := X.space.str.exists_chart_off_locus hτ 0 one_pos hη v
    exact hmin χ hχ (hr.trans_lt (τ.str.rank_lt_of_mem hη))
  exact ⟨τ.dim, ⟨⟨_, isOpenEmbeddingFamily_chart (Y := X.space) hτ (Fin 0 → ℝ)⟩⟩⟩

/-- Without basics every manifold is empty. -/
theorem isEmpty_noBasics (M : BManifold noBasics) : IsEmpty M.space.carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, g, hg⟩ := M
  obtain ⟨n, ⟨f⟩⟩ := exists_euclidean_hom (snglrNerve.space (yonedaEquiv σ)) x
  let U : BscInfty := ⟨Conical.euclidean n,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean n; ⟨φ, hφ, h⟩⟩
  obtain ⟨s, -⟩ := exists_over (X := snglrNerve.space (yonedaEquiv σ)) U f σ
    (snglrNerve.vertex_space _).symm
  exact (g.app (op ⦋0⦌) s).2

/-- Without basics no object of `Mfld(B)` under disjoint union lies over the family of a point. -/
theorem not_exists_mfldTensor_noBasics :
    ¬ ∃ x : (BManifold.mfldTensor noBasics ⊤) _⦋0⦌, x.base = famVertex (SnglrFam.single pt) := by
  rintro ⟨x, hx⟩
  let X := SnglrFam.single pt
  let i₀ : Fin X.card := (0 : Fin 1)
  have h : snglrMarkedNerve.forget.app _ (ptVertex X i₀) =
      snglrTensorNerve.map (𝟙 _) x.base := by rw [forget_ptVertex, hx, Functor.map_id_apply]
  have hs : BManifold.space (B := noBasics) (x.lift (𝟙 _) (ptVertex X i₀) h).1 =
      (X.mem i₀).space :=
    (congrArg snglrNerve.space ((x.over _ _ h).trans (member_ptVertex X i₀))).trans
      (snglrNerve.space_vertex _)
  have he := isEmpty_noBasics (x.lift (𝟙 _) (ptVertex X i₀) h).1
  rw [hs] at he
  exact he.false (0 : EuclideanSpace ℝ (Fin 0))

/-- Without basics every family is one of disks. -/
theorem disk_noBasics : BManifold.Disk noBasics ⊤ = ⊤ := by
  refine top_le_iff.1 ?_
  rintro d x - v
  intro m h
  have := isEmpty_noBasics (((BManifold.mfldTensor noBasics ⊤).map v.op x).lift (𝟙 _) m h).1
  exact ⟨PEmpty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, Set.ext fun z => this.elim z⟩

/-- An isomorphism over the base carries coCartesian edges to coCartesian ones, both ways. -/
theorem isCoCartesianEdge_iso_iff {K K' S : SSet.{1}} (i : K' ≅ K) (p : K ⟶ S) (e : K' _⦋1⦌) :
    IsCoCartesianEdge (i.hom ≫ p) e ↔ IsCoCartesianEdge p (i.hom.app _ e) := by
  have hinv : ∀ {d} (z : K.obj d), i.hom.app d (i.inv.app d z) = z := fun z =>
    ConcreteCategory.congr_hom (congr_app i.inv_hom_id _) z
  have hhom : ∀ {d} (z : K'.obj d), i.inv.app d (i.hom.app d z) = z := fun z =>
    ConcreteCategory.congr_hom (congr_app i.hom_inv_id _) z
  refine ⟨fun h n σ τ hσ he => ?_, fun h n σ τ hσ he => ?_⟩
  · obtain ⟨s, hs, hs'⟩ := h n (σ ≫ i.inv) τ (by simp [hσ])
      ((congrArg (i.inv.app _) he).trans (hhom e))
    exact ⟨s ≫ i.hom, by rw [← Category.assoc, hs, Category.assoc, i.inv_hom_id, Category.comp_id],
      by rw [Category.assoc, hs']⟩
  · obtain ⟨s, hs, hs'⟩ := h n (σ ≫ i.hom) τ (by rw [Category.assoc, hσ])
      (congrArg (i.hom.app _) he)
    exact ⟨s ≫ i.inv, by rw [← Category.assoc, hs, Category.assoc, i.hom_inv_id, Category.comp_id],
      by rw [Category.assoc, i.inv_hom_id_assoc, hs']⟩

/-- Inverse functors are adjoint. -/
def inverseAdjunction {C D : SSet.QCat.{1}} (F : C ⟶ D) (G : D ⟶ C) (h : F.hom ≫ G.hom = 𝟙 _)
    (h' : G.hom ≫ F.hom = 𝟙 _) : InfinityCat.Adjunction F G where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := ι₀_fst _
  ι₁_unit := (ι₁_fst _).trans h.symm
  ι₀_counit := (ι₀_fst _).trans h'.symm
  ι₁_counit := ι₁_fst _
  left_triangle := ⟨fst _ _ ≫ F.hom, by simp, by simp, by simp⟩
  right_triangle := ⟨fst _ _ ≫ G.hom, by simp, by simp, by simp⟩

variable {V : SSet.{1}} {K K' : SSet.{1}}

/-- Restriction along `j` of maps over pointed finite sets stays over them. -/
theorem pre_mem_fibre (j : K' ⟶ K) (q : V ⟶ NFin.{1}) (p : K ⟶ NFin.{1}) {d : SimplexCategoryᵒᵖ}
    {z : ((ihom K).obj V).obj d}
    (hz : z ∈ (fibre ((ihom K).map q) (homVertexEquiv K NFin.{1} p)).obj d) :
    ((MonoidalClosed.pre j).app V).app d z ∈
      (fibre ((ihom K').map q) (homVertexEquiv K' NFin.{1} (j ≫ p))).obj d := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨θ, ?_⟩
  have hnat := ConcreteCategory.congr_hom (congr_app ((MonoidalClosed.pre j).naturality q) d) z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
  have hv : ((MonoidalClosed.pre j).app NFin.{1}).app (op ⦋0⦌) (homVertexEquiv K NFin.{1} p) =
      homVertexEquiv K' NFin.{1} (j ≫ p) := rfl
  rw [← hnat, ← hθ, ← hv]
  exact (NatTrans.naturality_apply ((MonoidalClosed.pre j).app NFin.{1}) θ.op _).symm

/-- Restriction along an isomorphism of the sources. -/
def restrictIso (i : K' ≅ K) (q : V ⟶ NFin.{1}) (p : K ⟶ NFin.{1}) (S : Set (K _⦋1⦌))
    (p' : K' ⟶ NFin.{1}) (hp : i.hom ≫ p = p') (S' : Set (K' _⦋1⦌))
    (hS : ∀ e ∈ S', i.hom.app _ e ∈ S) :
    (BManifold.algebras q p S : SSet.{1}) ⟶ (BManifold.algebras q p' S' : SSet.{1}) :=
  Subcomplex.lift ((BManifold.algebras q p S).ι ≫ (MonoidalClosed.pre i.hom).app V) (by
    rintro d _ ⟨z, rfl⟩
    refine ⟨hp ▸ pre_mem_fibre i.hom q p z.2.1, fun v => ?_⟩
    intro e he
    have hz := z.2.2 v (i.hom.app _ e) (hS e he)
    have h : (homVertexEquiv K' V).symm (((ihom K').obj V).map v.op
        (((MonoidalClosed.pre i.hom).app V).app d z.1)) =
          i.hom ≫ (homVertexEquiv K V).symm (((ihom K).obj V).map v.op z.1) := by
      rw [← NatTrans.naturality_apply]
      refine (Equiv.symm_apply_eq _).2 ?_
      exact (congrArg (((MonoidalClosed.pre i.hom).app V).app _)
        ((homVertexEquiv K V).apply_symm_apply _)).symm.trans rfl
    exact (congrArg (fun F : K' ⟶ V => IsCoCartesianEdge q (F.app _ e)) h).mpr hz)

theorem restrictIso_ι (i : K' ≅ K) (q : V ⟶ NFin.{1}) (p : K ⟶ NFin.{1}) (S : Set (K _⦋1⦌))
    (p' : K' ⟶ NFin.{1}) (hp : i.hom ≫ p = p') (S' : Set (K' _⦋1⦌))
    (hS : ∀ e ∈ S', i.hom.app _ e ∈ S) :
    restrictIso i q p S p' hp S' hS ≫ (BManifold.algebras q p' S').ι =
      (BManifold.algebras q p S).ι ≫ (MonoidalClosed.pre i.hom).app V := by
  rfl

theorem restrictIso_comp (i : K' ≅ K) (j : K ≅ K') (hij : j.hom ≫ i.hom = 𝟙 K)
    (q : V ⟶ NFin.{1}) (p : K ⟶ NFin.{1}) (S : Set (K _⦋1⦌)) (p' : K' ⟶ NFin.{1})
    (hp : i.hom ≫ p = p') (S' : Set (K' _⦋1⦌)) (hS : ∀ e ∈ S', i.hom.app _ e ∈ S)
    (hp' : j.hom ≫ p' = p) (hS' : ∀ e ∈ S, j.hom.app _ e ∈ S') :
    restrictIso i q p S p' hp S' hS ≫ restrictIso j q p' S' p hp' S hS' = 𝟙 _ := by
  rw [← cancel_mono (BManifold.algebras q p S).ι, Category.assoc, restrictIso_ι,
    ← Category.assoc, restrictIso_ι, Category.assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, hij, MonoidalClosed.pre_id, Category.id_comp]
  rfl

/-- The symmetric monoidal functors are the algebras for all coCartesian edges. -/
theorem funTensor_eq_algebras (p : K ⟶ NFin.{1}) (q : V ⟶ NFin.{1}) :
    FunTensor p q = BManifold.algebras q p {e | IsCoCartesianEdge p e} := by
  ext d z
  refine and_congr_right fun hz => forall_congr' fun v => ?_
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
  apply (homVertexEquiv K NFin.{1}).injective
  rw [← SymmetricMonoidalSanity.ihom_map_homVertexEquiv, Equiv.apply_symm_apply,
    NatTrans.naturality_apply, ← hθ]
  refine ((Functor.map_comp_apply ((ihom K).obj NFin.{1}) θ.op v.op _).symm.trans ?_)
  exact (congrArg (fun ψ : ⦋0⦌ ⟶ ⦋0⦌ => ((ihom K).obj NFin.{1}).map ψ.op _)
    (Subsingleton.elim (v ≫ θ) (𝟙 _))).trans (Functor.map_id_apply _ _ _)

/-- Without basics restriction is inverse to extension, whatever the target: factorization
homology exists, and gives back the algebra. -/
theorem exists_factorizationHomology_noBasics (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q] :
    ∃ G, BManifold.factorizationHomology noBasics q G := by
  have hiso : IsIso (BManifold.Disk noBasics ⊤).ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 ⟨Subtype.val_injective,
      fun z => ⟨⟨z, by rw [disk_noBasics]; trivial⟩, rfl⟩⟩
  let i := @asIso _ _ _ _ (BManifold.Disk noBasics ⊤).ι hiso
  have hp : i.inv ≫ BManifold.Disk.proj noBasics ⊤ = BManifold.mfldTensor.proj noBasics ⊤ := by
    change i.inv ≫ i.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  have hdown : ∀ e : (BManifold.Disk noBasics ⊤ : SSet.{1}) _⦋1⦌,
      e ∈ {e | IsCoCartesianEdge (BManifold.Disk.proj noBasics ⊤) e} →
        i.hom.app _ e ∈ {e | IsCoCartesianEdge (BManifold.mfldTensor.proj noBasics ⊤) e} :=
    fun e he => (isCoCartesianEdge_iso_iff i _ e).1 he
  have hup : ∀ e : (BManifold.mfldTensor noBasics ⊤) _⦋1⦌,
      e ∈ {e | IsCoCartesianEdge (BManifold.mfldTensor.proj noBasics ⊤) e} →
        i.inv.app _ e ∈ {e | IsCoCartesianEdge (BManifold.Disk.proj noBasics ⊤) e} := fun e he =>
    (isCoCartesianEdge_iso_iff i.symm _ e).1 (by rwa [Iso.symm_hom, hp])
  let e₁ := eqToHom (congrArg (fun S : SSet.Subcomplex _ => (S : SSet.{1}))
    (funTensor_eq_algebras (BManifold.mfldTensor.proj noBasics ⊤) q))
  let R := restrictIso i q _ _ (BManifold.Disk.proj noBasics ⊤) rfl _ hdown
  let G := restrictIso i.symm q _ _ (BManifold.mfldTensor.proj noBasics ⊤) hp _ hup
  have hG : ∀ d z, ((R.app d (G.app d z)).1 = z.1) := fun d z => by
    refine (ConcreteCategory.congr_hom (congr_app (congrArg (fun t => t.app V)
      (MonoidalClosed.pre_map i.hom i.inv)) d) z.1).symm.trans ?_
    rw [i.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  have hR : ∀ d z, ((G.app d (R.app d z)).1 = z.1) := fun d z => by
    refine (ConcreteCategory.congr_hom (congr_app (congrArg (fun t => t.app V)
      (MonoidalClosed.pre_map i.inv i.hom)) d) z.1).symm.trans ?_
    rw [i.inv_hom_id, MonoidalClosed.pre_id]
    rfl
  have h₁ := congrArg (fun S : SSet.Subcomplex _ => (S : SSet.{1}))
    (funTensor_eq_algebras (BManifold.Disk.proj noBasics ⊤) q)
  have h₂ := congrArg (fun S : SSet.Subcomplex _ => (S : SSet.{1}))
    (funTensor_eq_algebras (BManifold.mfldTensor.proj noBasics ⊤) q)
  have hval : ∀ {T T' : ((ihom (BManifold.mfldTensor noBasics ⊤)).obj V).Subcomplex} (h : T = T'),
      eqToHom (congrArg (fun S : SSet.Subcomplex _ => (S : SSet.{1})) h) ≫ T'.ι = T.ι := by
    rintro T _ rfl
    simp
  have hval' : ∀ {T T' : ((ihom (BManifold.Disk noBasics ⊤ : SSet.{1})).obj V).Subcomplex}
      (h : T = T'), eqToHom (congrArg (fun S : SSet.Subcomplex _ => (S : SSet.{1})) h) ≫ T'.ι =
        T.ι := by
    rintro T _ rfl
    simp
  refine ⟨ObjectProperty.homMk (eqToHom h₁ ≫ G ≫ eqToHom h₂.symm),
    ObjectProperty.homMk (e₁ ≫ R ≫ eqToHom h₁.symm), ?_, ⟨inverseAdjunction _ _ ?_ ?_⟩⟩
  · simp only [ObjectProperty.homMk_hom, Category.assoc]
    rw [hval' (funTensor_eq_algebras _ q).symm]
    exact (congrArg (e₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hval (funTensor_eq_algebras _ q))))
  · have : G ≫ R = 𝟙 _ := by ext d z; exact Subtype.ext (hG d z)
    simp [e₁, reassoc_of% this]
  · have : R ≫ G = 𝟙 _ := by ext d z; exact Subtype.ext (hR d z)
    simp [e₁, reassoc_of% this]

/-- Without basics the operad of disks over a manifold is all of the operad over it, and relative
factorization homology exists for every target. -/
theorem exists_relFactorizationHomology_noBasics (X : BManifold noBasics) (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q] : ∃ G, BManifold.relFactorizationHomology X q G := by
  have htop : BManifold.DiskOver X = ⊤ := by
    refine top_le_iff.1 ?_
    rintro d x - v
    have hx : (BManifold.MfldOver.toMfld X).app _ ((BManifold.MfldOver X).map v.op x) ∈
        (BManifold.Disk noBasics ⊤).obj (op ⦋0⦌) := by
      rw [disk_noBasics]
      trivial
    rw [BManifold.Disk, vertex_mem_fullSubcomplex_iff] at hx
    exact hx
  have hι : ∀ (K : SSet.{1}) (S : K.Subcomplex), S = ⊤ → IsIso S.ι := fun K S hS => by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 ⟨Subtype.val_injective,
      fun z => ⟨⟨z, by rw [hS]; trivial⟩, rfl⟩⟩
  let i := @asIso _ _ _ _ (BManifold.DiskOver X).ι (hι _ _ htop)
  let j := @asIso _ _ _ _ (BManifold.Disk noBasics ⊤).ι (hι _ _ disk_noBasics)
  have hpre : ∀ e, BManifold.DiskOver.IsPreCoCartesian X e ↔
      BManifold.MfldOver.IsPreCoCartesian X (i.hom.app _ e) := fun e =>
    isCoCartesianEdge_iso_iff j (BManifold.mfldTensor.proj noBasics ⊤) _
  have hp : i.inv ≫ BManifold.DiskOver.proj X = BManifold.MfldOver.proj X := by
    change i.inv ≫ i.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  let R := restrictIso i q (BManifold.MfldOver.proj X) {e | BManifold.MfldOver.IsPreCoCartesian X e}
    (BManifold.DiskOver.proj X) rfl {e | BManifold.DiskOver.IsPreCoCartesian X e}
    fun e he => (hpre e).1 he
  let G := restrictIso i.symm q (BManifold.DiskOver.proj X)
    {e | BManifold.DiskOver.IsPreCoCartesian X e} (BManifold.MfldOver.proj X) hp
    {e | BManifold.MfldOver.IsPreCoCartesian X e} fun e he => by
      refine (hpre _).2 ?_
      have h : i.hom.app _ (i.inv.app _ e) = e :=
        ConcreteCategory.congr_hom (congr_app i.inv_hom_id _) e
      exact (congrArg (BManifold.MfldOver.IsPreCoCartesian X) h).mpr he
  refine ⟨ObjectProperty.homMk G, ObjectProperty.homMk R, ?_,
    ⟨inverseAdjunction _ _ ?_ ?_⟩⟩
  · apply restrictIso_ι
    exacts [rfl, fun e he => (hpre e).1 he]
  · exact restrictIso_comp (S := _) (S' := _) i.symm i i.hom_inv_id q _ _ hp
      (hS := fun e he => (hpre _).2 ((congrArg (BManifold.MfldOver.IsPreCoCartesian X)
        (ConcreteCategory.congr_hom (congr_app i.inv_hom_id _) e)).mpr he)) rfl
      fun e he => (hpre e).1 he
  · exact restrictIso_comp (S := _) (S' := _) i i.symm i.inv_hom_id q _ _ rfl
      (hS := fun e he => (hpre e).1 he) hp fun e he => (hpre _).2
        ((congrArg (BManifold.MfldOver.IsPreCoCartesian X)
          (ConcreteCategory.congr_hom (congr_app i.inv_hom_id _) e)).mpr he)

end BManifoldTensorSanity

end
