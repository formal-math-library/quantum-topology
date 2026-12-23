/-
Disjoint union of manifolds with a structure on their basics, and factorization homology.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.OperadColor
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Topology.Stratified.Conical.Families

/-!
# The operads of `B`-manifolds and factorization homology

A simplicial set `O` of finite families, with its simplices of marked members and their members in
`C`, turns a map `E ⟶ C` into the families of objects of `E`: a simplex is one of `O` with a lift
to `E` of every member over it.  Lifting the members of families of singular manifolds to
`B`-manifolds gives `Mfld(B)` with disjoint union, and lifting those members once more to the
slice over a `B`-manifold `X` gives the ∞-operad `Mfld(B)_{/X}`.  `Mfld(B)` is taken on the
`B`-manifolds whose space has a property `P`: on all of them for `P = ⊤`, by default on the second
countable ones.

## Main definitions

* `BManifold.mfldTensor B`, `BManifold.Disk B`: `Mfld(B)` and `Disk(B)` under disjoint union.
* `BManifold.mfldTensorBar B`, `BManifold.DiskBar B`: their versions of the ordinary category of
  open embeddings.
* `BManifold.MfldOver X`, `BManifold.DiskOver X`, `BManifold.MfldBarOver X`,
  `BManifold.DiskBarOver X`: the ∞-operads over `X`.
* `BManifold.factorizationHomology`, `BManifold.relFactorizationHomology`: left adjoints to
  restriction of algebras.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SSet Topology InfinityCat

noncomputable section

namespace BManifold

/-! ### Families of objects of `E` -/

variable {O M C E : SSet.{1}} (π : M ⟶ O) (mem : M ⟶ C) (f : E ⟶ C)

/-- A simplex `base` of `O` with a lift to `E`, natural in the simplex, of the member of each
marked simplex over it. -/
def Members (n : SimplexCategoryᵒᵖ) : Type 1 :=
  Σ' (base : O.obj n)
    (lift : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (m : M.obj k),
      π.app k m = O.map θ base → E.obj k),
    (∀ ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (η : k ⟶ l) (m : M.obj k)
      (h : π.app k m = O.map θ base) (h' : π.app l (M.map η m) = O.map (θ ≫ η) base),
      lift (θ ≫ η) (M.map η m) h' = E.map η (lift θ m h)) ∧
    ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (m : M.obj k) (h : π.app k m = O.map θ base),
      f.app k (lift θ m h) = mem.app k m

variable {π mem f}

/-- The simplex of families. -/
abbrev Members.base {n : SimplexCategoryᵒᵖ} (x : Members π mem f n) : O.obj n :=
  x.1

/-- The lift of a member. -/
abbrev Members.lift {n : SimplexCategoryᵒᵖ} (x : Members π mem f n) ⦃k : SimplexCategoryᵒᵖ⦄
    (θ : n ⟶ k) (m : M.obj k) (h : π.app k m = O.map θ x.base) : E.obj k :=
  x.2.1 θ m h

theorem Members.natural {n : SimplexCategoryᵒᵖ} (x : Members π mem f n)
    ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (η : k ⟶ l) (m : M.obj k)
    (h : π.app k m = O.map θ x.base) (h' : π.app l (M.map η m) = O.map (θ ≫ η) x.base) :
    x.lift (θ ≫ η) (M.map η m) h' = E.map η (x.lift θ m h) :=
  x.2.2.1 θ η m h h'

theorem Members.over {n : SimplexCategoryᵒᵖ} (x : Members π mem f n) ⦃k : SimplexCategoryᵒᵖ⦄
    (θ : n ⟶ k) (m : M.obj k) (h : π.app k m = O.map θ x.base) :
    f.app k (x.lift θ m h) = mem.app k m :=
  x.2.2.2 θ m h

theorem Members.ext' {n : SimplexCategoryᵒᵖ} {x y : Members π mem f n} (h : x.base = y.base)
    (h' : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (m : M.obj k) (e : π.app k m = O.map θ x.base)
      (e' : π.app k m = O.map θ y.base), x.lift θ m e = y.lift θ m e') : x = y := by
  obtain ⟨a, φ, _⟩ := x
  obtain ⟨b, ψ, _⟩ := y
  obtain rfl : a = b := h
  obtain rfl : φ = ψ := funext fun k => funext fun θ => funext fun m => funext fun e => h' θ m e e
  rfl

theorem Members.lift_congr {n k : SimplexCategoryᵒᵖ} (x : Members π mem f n) {θ θ' : n ⟶ k}
    (hθ : θ = θ') (m : M.obj k) (h : π.app k m = O.map θ x.base)
    (h' : π.app k m = O.map θ' x.base) : x.lift θ m h = x.lift θ' m h' := by
  subst hθ; rfl

/-- The action of a simplicial operator. -/
def Members.restrict {n l : SimplexCategoryᵒᵖ} (η : n ⟶ l) (x : Members π mem f n) :
    Members π mem f l :=
  ⟨O.map η x.base,
    fun k θ m h => x.lift (η ≫ θ) m (h.trans (Functor.map_comp_apply O η θ x.base).symm),
    fun k l' θ η' m h h' => by
      have e : π.app l' (M.map η' m) = O.map ((η ≫ θ) ≫ η') x.base :=
        h'.trans (by rw [Category.assoc, Functor.map_comp_apply O η (θ ≫ η')])
      refine Eq.trans ?_ (x.natural (η ≫ θ) η' m _ e)
      exact x.lift_congr (Category.assoc _ _ _).symm _ _ _,
    fun k θ m h => x.over _ m _⟩

theorem Members.map_id_base {n : SimplexCategoryᵒᵖ} (x : Members π mem f n) :
    O.map (𝟙 n) x.base = x.base := by simp

theorem Members.map_comp_base {n k l : SimplexCategoryᵒᵖ} (x : Members π mem f n) (η : n ⟶ k)
    (η' : k ⟶ l) : O.map (η ≫ η') x.base = O.map η' (O.map η x.base) := by simp

variable (π mem f)

/-- The simplicial set of `Members`. -/
def alongMembers : SSet.{1} where
  obj := Members π mem f
  map η := TypeCat.ofHom fun x => x.restrict η
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Members.ext' x.map_id_base fun k θ m e e' =>
      x.lift_congr (Category.id_comp θ) m _ e'
  map_comp η η' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Members.ext' (x.map_comp_base η η') fun k θ m e e' =>
      x.lift_congr (Category.assoc η η' θ) m _ _

/-- The underlying family. -/
def alongMembers.toBase : alongMembers π mem f ⟶ O where
  app _ := TypeCat.ofHom fun x => x.base
  naturality _ _ _ := rfl

/-- The families of objects of `E` with a marked member. -/
def marked : SSet.{1} where
  obj n := {z : Members π mem f n × M.obj n // π.app n z.2 = z.1.base}
  map η := TypeCat.ofHom fun z => ⟨(z.1.1.restrict η, M.map η z.1.2),
    (NatTrans.naturality_apply π η z.1.2).trans (congrArg (O.map η) z.2)⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((alongMembers π mem f).map_id n) z.1.1
    · exact ConcreteCategory.congr_hom (M.map_id n) z.1.2
  map_comp η η' := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((alongMembers π mem f).map_comp η η') z.1.1
    · exact ConcreteCategory.congr_hom (M.map_comp η η') z.1.2

/-- Forgetting the mark. -/
def marked.forget : marked π mem f ⟶ alongMembers π mem f where
  app _ := TypeCat.ofHom fun z => z.1.1
  naturality _ _ _ := rfl

/-- The marked member, an object of `E`. -/
def marked.member : marked π mem f ⟶ E where
  app n := TypeCat.ofHom fun z => z.1.1.lift (𝟙 n) z.1.2
    (z.2.trans z.1.1.map_id_base.symm)
  naturality n l η := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change z.1.1.lift (η ≫ 𝟙 l) (M.map η z.1.2) _ =
      E.map η (z.1.1.lift (𝟙 n) z.1.2 _)
    rw [← z.1.1.natural (𝟙 n) η z.1.2 _ (by
      rw [Category.id_comp]
      exact (NatTrans.naturality_apply π η z.1.2).trans (congrArg (O.map η) z.2))]
    exact z.1.1.lift_congr (by simp) _ _ _

/-! ### `Mfld(B)` and `Disk(B)` with disjoint union -/

variable (B : CategoryOfBasics)

/-- The full simplicial subset of `Mfld(B)` on the `B`-manifolds whose space has the property
`P`. -/
abbrev mfldOn (P : ∀ (X : Type) [TopologicalSpace X], Prop) : SSet.{1} :=
  fullSubcomplex (mfld B) {X : BManifold B | P X.space.carrier}

/-- The singular manifold of a `B`-manifold whose space has the property `P`. -/
abbrev forgetOn (P : ∀ (X : Type) [TopologicalSpace X], Prop) : mfldOn B P ⟶ snglrNerve :=
  (fullSubcomplex _ _).ι ≫ forget B

/-- `Mfld(B)` under disjoint union, as a category of operators: a simplex of families of singular
manifolds with a lift to `Mfld(B)` for the members over it.  The `B`-manifolds are those whose space
has the property `P`: all of them for `P = ⊤`, by default the second countable ones.  It is
symmetric monoidal if `P` passes to open parts and finite unions, as second countability does.

See more: ayala-francis-tanaka-stratified p.15
Convention: P = ⊤ gives all B-manifolds; by default they are second countable, i.e. generated by basics as p.9 says all are, which fails as we read it for uncountably many points; since each basic is connected a structure on a disjoint union is one on each member, so the pullback that defines the monoidal structure is formed by lifting member by member. -/
def mfldTensor (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    SSet.{1} :=
  alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B P)

/-- The map to pointed finite sets: `Mfld(B)` with disjoint union.

See more: ayala-francis-tanaka-stratified p.15
Convention: as for `BManifold.mfldTensor`. -/
def mfldTensor.proj
    (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    mfldTensor B P ⟶ NFin.{1} :=
  alongMembers.toBase _ _ _ ≫ snglrTensorNerve.proj

/-- The families of `B`-manifolds with a marked member. -/
def mfldTensorMarked : SSet.{1} :=
  marked snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤)

/-- The marked member, a `B`-manifold. -/
def mfldTensorMarked.member : mfldTensorMarked B ⟶ mfld B :=
  marked.member _ _ _ ≫ (fullSubcomplex _ _).ι

/-- The families of disks: every member is a finite disjoint union of basics. -/
def diskFamilies
    (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    Set ((mfldTensor B P) _⦋0⦌) :=
  {x | ∀ (m : snglrMarkedNerve _⦋0⦌)
      (h : snglrMarkedNerve.forget.app _ m = snglrTensorNerve.map (𝟙 _) x.base),
    (x.lift (𝟙 _) m h).1 ∈ IsDisk B}

/-- `Disk(B)`: the full symmetric monoidal subcategory of `Mfld(B)`, under disjoint union, on
the finite disjoint unions of objects of `B`, the empty one included.  It is given as the full
simplicial subset on the finite families of those, in `Mfld(B)` for the property `P`.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.15
Convention: by default Mfld(B) is on second countable manifolds (P = ⊤: all), or else the theorem on homology theories, as we formalise it, fails in Lean; every disk is one; smallest full symmetric monoidal subcategory = its objects; category of operators over pointed finite sets, lifting member by member disjointly embedded families. -/
def Disk (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    (mfldTensor B P).Subcomplex :=
  fullSubcomplex _ (diskFamilies B P)

/-- The map of `Disk(B)` to pointed finite sets. -/
def Disk.proj (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    (Disk B P : SSet.{1}) ⟶ NFin.{1} :=
  (Disk B P).ι ≫ mfldTensor.proj B P

/-- The symmetric monoidal ∞-categories `Disk(B) ⊂ Mfld(B)`: the `B`-disks, those `B`-manifolds
whose singular manifold is a disjoint union of finitely many basics, among all `B`-manifolds, both
under disjoint union and over pointed finite sets, with the inclusion.

See more: ayala-francis-primer p.45
See more: ayala-francis-tanaka-stratified p.9
See more: ayala-francis-tanaka-stratified p.15
Convention: as for `BManifold.Disk`, but of all B-manifolds by default, for another P of those whose space has the property; an arrow over pointed finite sets from Disk(B) to Mfld(B), the two ∞-categories being the parts of the two objects over the pointed set with one element. -/
def Disk.inclusion (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤) : Arrow (Over NFin.{1}) :=
  Arrow.mk (Over.homMk (Disk B P).ι : Over.mk (Disk.proj B P) ⟶ Over.mk (mfldTensor.proj B P))

/-- The families of `B`-manifolds in the ordinary category of open embeddings: the pullback
along the nerve of the category of families, whose morphisms are single embeddings. -/
def mfldTensorBar : SSet.{1} :=
  Limits.pullback (CoherentNerve.ofNerve SnglrFam : nerve SnglrFam ⟶ snglrTensorNerve)
    (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve)

/-- The functor from the ordinary to the enriched families. -/
def mfldTensorBar.toMfld : mfldTensorBar B ⟶ mfldTensor B ⊤ :=
  Limits.pullback.snd _ _

/-- The map to pointed finite sets of the ordinary version. -/
def mfldTensorBar.proj : mfldTensorBar B ⟶ NFin.{1} :=
  mfldTensorBar.toMfld B ≫ mfldTensor.proj B ⊤

/-- The barred `Disk(B)`: the disks in the ordinary category of `B`-manifolds and open
embeddings, under disjoint union.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.15
Convention: as for `BManifold.Disk` with P = ⊤; the barred category is the one with sets of open embeddings as morphisms (the source has the functor go from it to the enriched one), pulled back from the families in the nerve of that category. -/
def DiskBar : (mfldTensorBar B).Subcomplex :=
  fullSubcomplex _ ((mfldTensorBar.toMfld B).app (op ⦋0⦌) ⁻¹' diskFamilies B ⊤)

/-- The map of the barred `Disk(B)` to pointed finite sets. -/
def DiskBar.proj : (DiskBar B : SSet.{1}) ⟶ NFin.{1} :=
  (DiskBar B).ι ≫ mfldTensorBar.proj B

/-! ### The ∞-operads over a `B`-manifold -/

variable {B} (X : BManifold B)

/-- The slice over `X` of `Mfld(B)`. -/
def sliceForget : altSliceOver (Y := Δ[0]) (W := mfld B) (SSet.const X) ⟶ mfld B :=
  altSliceOver.forget _

/-- The ∞-operad `Mfld(B)_{/X}`: a simplex is a simplex of families of `B`-manifolds with, for
the members over it, a lift to the slice over `X`.  So a colour is a `B`-manifold with a map to
`X`, and an object over `⟨k⟩` is `k` of them, overlapping or not.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.14
Convention: Mfld(B) under disjoint union is `mfldTensor B ⊤`, of all B-manifolds, over pointed finite sets by `mfldTensor.proj`; the pullback defining the slice ∞-operad is formed member by member in the fat slice; an ∞-operad is given by its simplicial set, here with `MfldOver.proj` and `MfldOver.toMfld`. -/
def MfldOver : SSet.{1} :=
  alongMembers
    (marked.forget _ _ _ : mfldTensorMarked B ⟶ mfldTensor B ⊤)
    (mfldTensorMarked.member B) (sliceForget X)

/-- The map of ∞-operads `Mfld(B)_{/X} ⟶ Mfld(B)`. -/
def MfldOver.toMfld : MfldOver X ⟶ mfldTensor B ⊤ :=
  alongMembers.toBase _ _ _

/-- The map of `Mfld(B)_{/X}` to pointed finite sets. -/
def MfldOver.proj : MfldOver X ⟶ NFin.{1} :=
  MfldOver.toMfld X ≫ mfldTensor.proj B ⊤

/-- The ∞-operad `Disk(B)_{/X}`: the part of `Mfld(B)_{/X}` over `Disk(B)`, its colours being
the disks with a map to `X`.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.14
See more: ayala-francis-tanaka-stratified p.15
Convention: as for `BManifold.MfldOver`. -/
def DiskOver : (MfldOver X).Subcomplex :=
  fullSubcomplex _ ((MfldOver.toMfld X).app (op ⦋0⦌) ⁻¹' diskFamilies B ⊤)

/-- The map of `Disk(B)_{/X}` to pointed finite sets. -/
def DiskOver.proj : (DiskOver X : SSet.{1}) ⟶ NFin.{1} :=
  (DiskOver X).ι ≫ MfldOver.proj X

/-- The map of `Disk(B)_{/X}` to `Disk(B)`. -/
def DiskOver.toDisk : (DiskOver X : SSet.{1}) ⟶ (Disk B ⊤ : SSet.{1}) where
  app n := TypeCat.ofHom fun x => ⟨(MfldOver.toMfld X).app n x.1, fun v => by
    have h := x.2 v
    rwa [Set.mem_preimage, NatTrans.naturality_apply (MfldOver.toMfld X) v.op x.1] at h⟩
  naturality n l η := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact NatTrans.naturality_apply (MfldOver.toMfld X) η x.1

/-- An edge of `Disk(B)_{/X}` is pre-coCartesian when its image in `Disk(B)` is coCartesian. -/
def DiskOver.IsPreCoCartesian (e : (DiskOver X : SSet.{1}) _⦋1⦌) : Prop :=
  IsCoCartesianEdge (Disk.proj B ⊤) ((DiskOver.toDisk X).app _ e)

/-- An edge of `Mfld(B)_{/X}` is pre-coCartesian when its image in `Mfld(B)` is coCartesian. -/
def MfldOver.IsPreCoCartesian (e : (MfldOver X) _⦋1⦌) : Prop :=
  IsCoCartesianEdge (mfldTensor.proj B ⊤) ((MfldOver.toMfld X).app _ e)

/-- The commutation of the member functors with the inclusion of ordinary in coherent nerves. -/
theorem member_ofNerve {n : SimplexCategoryᵒᵖ} (S : (nerve SnglrFamPt).obj n) :
    snglrMarkedNerve.member.app n ((CoherentNerve.ofNerve SnglrFamPt).app n S) =
      (CoherentNerve.ofNerve SnglrInfty).app n
        ((nerveMap (CoherentNerve.underlying SnglrFamPt.member)).app n S) :=
  CoherentNerve.ofOrderFunctor_comp_enriched _ _

/-- The commutation of the forgetful functors with the inclusion of ordinary in coherent
nerves. -/
theorem forget_ofNerve {n : SimplexCategoryᵒᵖ} (S : (nerve SnglrFamPt).obj n) :
    snglrMarkedNerve.forget.app n ((CoherentNerve.ofNerve SnglrFamPt).app n S) =
      (CoherentNerve.ofNerve SnglrFam).app n
        ((nerveMap (CoherentNerve.underlying SnglrFamPt.forget)).app n S) :=
  CoherentNerve.ofOrderFunctor_comp_enriched _ _

variable (B) in
/-- The ordinary families with a marked member. -/
def mfldTensorBarMarked : SSet.{1} :=
  Limits.pullback
    (Limits.pullback.fst _ _ : mfldTensorBar B ⟶ nerve SnglrFam)
    (nerveMap (CoherentNerve.underlying SnglrFamPt.forget) : nerve SnglrFamPt ⟶ nerve SnglrFam)

theorem mfldTensorBarMarked.toMarked_mem {n : SimplexCategoryᵒᵖ}
    (z : (mfldTensorBarMarked B).obj n) :
    snglrMarkedNerve.forget.app n ((CoherentNerve.ofNerve SnglrFamPt).app n
        ((Limits.pullback.snd _ _ : mfldTensorBarMarked B ⟶ nerve SnglrFamPt).app n z)) =
      ((mfldTensorBar.toMfld B).app n
        ((Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B).app n z)).base := by
  have h₁ := ConcreteCategory.congr_hom (congr_app (Limits.pullback.condition
    (f := (Limits.pullback.fst _ _ : mfldTensorBar B ⟶ nerve SnglrFam))
    (g := nerveMap (CoherentNerve.underlying SnglrFamPt.forget))) n) z
  have h₂ := ConcreteCategory.congr_hom (congr_app (Limits.pullback.condition
    (f := (CoherentNerve.ofNerve SnglrFam : nerve SnglrFam ⟶ snglrTensorNerve))
    (g := (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve))) n)
    ((Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B).app n z)
  exact (forget_ofNerve _).trans
    ((congrArg ((CoherentNerve.ofNerve SnglrFam).app n) h₁.symm).trans h₂)

variable (B) in
/-- The ordinary families with a marked member among the enriched ones. -/
def mfldTensorBarMarked.toMarked : mfldTensorBarMarked B ⟶ mfldTensorMarked B where
  app n := TypeCat.ofHom fun z =>
    ⟨((mfldTensorBar.toMfld B).app n
        ((Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B).app n z),
      (CoherentNerve.ofNerve SnglrFamPt).app n
        ((Limits.pullback.snd _ _ : mfldTensorBarMarked B ⟶ nerve SnglrFamPt).app n z)),
      mfldTensorBarMarked.toMarked_mem z⟩
  naturality n l η := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom
        (((Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B) ≫
          mfldTensorBar.toMfld B).naturality η) z
    · exact ConcreteCategory.congr_hom
        (((Limits.pullback.snd _ _ : mfldTensorBarMarked B ⟶ nerve SnglrFamPt) ≫
          CoherentNerve.ofNerve SnglrFamPt).naturality η) z

variable (B) in
/-- The marked member in the ordinary category of `B`-manifolds. -/
def mfldTensorBarMarked.member : mfldTensorBarMarked B ⟶ category B :=
  Limits.pullback.lift
    ((Limits.pullback.snd _ _ : mfldTensorBarMarked B ⟶ nerve SnglrFamPt) ≫
      nerveMap (CoherentNerve.underlying SnglrFamPt.member))
    (mfldTensorBarMarked.toMarked B ≫ mfldTensorMarked.member B) (by
      ext n z
      refine Eq.trans (member_ofNerve _).symm ?_
      exact (((mfldTensorBarMarked.toMarked B).app n z).1.1.over _ _ _).symm)

/-- The barred ∞-operad `Mfld(B)_{/X}`, of the ordinary category of `B`-manifolds and open
embeddings over `X`.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.14
Convention: as for `BManifold.MfldOver`, the structure maps being `BManifold.MfldBarOver.proj` and `BManifold.MfldBarOver.toMfldBar`; X is given as an object of the barred category, whose objects are the B-manifolds. -/
def MfldBarOver (X : (category B) _⦋0⦌) : SSet.{1} :=
  alongMembers
    (Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B)
    (mfldTensorBarMarked.member B)
    (altSliceOver.forget _ :
      altSliceOver (Y := Δ[0]) (W := category B) (SSet.const X) ⟶ category B)

/-- The map of the barred `Mfld(B)_{/X}` to the barred `Mfld(B)`. -/
def MfldBarOver.toMfldBar (X : (category B) _⦋0⦌) : MfldBarOver X ⟶ mfldTensorBar B :=
  alongMembers.toBase _ _ _

/-- The map of the barred `Mfld(B)_{/X}` to pointed finite sets. -/
def MfldBarOver.proj (X : (category B) _⦋0⦌) : MfldBarOver X ⟶ NFin.{1} :=
  MfldBarOver.toMfldBar X ≫ mfldTensorBar.proj B

/-- The barred ∞-operad `Disk(B)_{/X}`: the part of the barred `Mfld(B)_{/X}` over the barred
disks.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.14
Convention: as for `BManifold.MfldBarOver`, its map to pointed finite sets being `BManifold.DiskBarOver.proj`. -/
def DiskBarOver (X : (category B) _⦋0⦌) : (MfldBarOver X).Subcomplex :=
  fullSubcomplex _ ((MfldBarOver.toMfldBar X).app (op ⦋0⦌) ⁻¹' (DiskBar B).obj (op ⦋0⦌))

/-- The map of the barred `Disk(B)_{/X}` to pointed finite sets. -/
def DiskBarOver.proj (X : (category B) _⦋0⦌) : (DiskBarOver X : SSet.{1}) ⟶ NFin.{1} :=
  (DiskBarOver X).ι ≫ MfldBarOver.proj X

/-! ### Factorization homology -/

variable {V : SSet.{1}} (q : V ⟶ NFin.{1})

/-- The ∞-category of maps over pointed finite sets that carry the edges in `P` to coCartesian
edges. -/
def algebras {K : SSet.{1}} (p : K ⟶ NFin.{1}) (P : Set (K _⦋1⦌)) :
    ((ihom K).obj V).Subcomplex :=
  fibre ((ihom K).map q) (homVertexEquiv K NFin.{1} p) ⊓
    fullSubcomplex ((ihom K).obj V)
      {F | ∀ e ∈ P, IsCoCartesianEdge q (((homVertexEquiv K V).symm F).app _ e)}

instance quasicategory_algebras [InnerFibration q] {K : SSet.{1}} (p : K ⟶ NFin.{1})
    (P : Set (K _⦋1⦌)) : Quasicategory (algebras q p P : SSet.{1}) :=
  quasicategory_inf_fullSubcomplex _ _

variable (B) [IsSymmetricMonoidal q]

/-- The map `G` from `Disk(B)`-algebras in `V` to symmetric monoidal functors on `Mfld(B)` *is
factorization homology*: it is left adjoint to the functor that restricts along
`Disk(B) ⊂ Mfld(B)`.  Such a `G` need not exist.

See more: ayala-francis-tanaka-stratified p.17
See more: ayala-francis-tanaka-stratified p.16
See more: ayala-francis-tanaka-stratified p.17
Convention: a functor is given with the property of being one; the restriction R is the functor that precomposition with the inclusion gives on the two functor ∞-categories, unique if it exists. -/
def factorizationHomology
    (G : ((⟨(FunTensor (Disk.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1})) ⟶
      (⟨(FunTensor (mfldTensor.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1})) : Prop :=
  ∃ R : (⟨(FunTensor (mfldTensor.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1}) ⟶
      (⟨(FunTensor (Disk.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1}),
    R.hom ≫ (FunTensor (Disk.proj B ⊤) q).ι =
      (FunTensor (mfldTensor.proj B ⊤) q).ι ≫ (MonoidalClosed.pre (Disk B ⊤).ι).app V ∧
    Nonempty (InfinityCat.Adjunction G R)

variable {B}

/-- The map `G` from algebras on `Disk(B)_{/X}` in `V` to those on `Mfld(B)_{/X}` *is relative
factorization homology*: it is left adjoint to restriction along `Disk(B)_{/X} ⊂ Mfld(B)_{/X}`.
On each side an algebra is a map over pointed finite sets that carries pre-coCartesian edges
to coCartesian ones.

See more: ayala-francis-tanaka-stratified p.17
See more: ayala-francis-tanaka-stratified p.16
See more: ayala-francis-tanaka-stratified p.17
Convention: as for `BManifold.factorizationHomology`. -/
def relFactorizationHomology
    (G : ((⟨(algebras q (DiskOver.proj X) {e | DiskOver.IsPreCoCartesian X e} : SSet.{1}),
        inferInstance⟩ : SSet.QCat.{1})) ⟶
      (⟨(algebras q (MfldOver.proj X) {e | MfldOver.IsPreCoCartesian X e} : SSet.{1}),
        inferInstance⟩ : SSet.QCat.{1})) : Prop :=
  ∃ R : (⟨(algebras q (MfldOver.proj X) {e | MfldOver.IsPreCoCartesian X e} : SSet.{1}),
        inferInstance⟩ : SSet.QCat.{1}) ⟶
      (⟨(algebras q (DiskOver.proj X) {e | DiskOver.IsPreCoCartesian X e} : SSet.{1}),
        inferInstance⟩ : SSet.QCat.{1}),
    R.hom ≫ (algebras q (DiskOver.proj X) {e | DiskOver.IsPreCoCartesian X e}).ι =
      (algebras q (MfldOver.proj X) {e | MfldOver.IsPreCoCartesian X e}).ι ≫
        (MonoidalClosed.pre (DiskOver X).ι).app V ∧
    Nonempty (InfinityCat.Adjunction G R)

end BManifold
