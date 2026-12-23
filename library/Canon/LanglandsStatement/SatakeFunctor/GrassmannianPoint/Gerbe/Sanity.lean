import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeFibre
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Twist
import Canon.Lemmas.LanglandsStatement.MobiusLine
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian
import Canon.Lemmas.LanglandsStatement.UnpuncturedDisc
import Canon.Lemmas.SatakeTheory.PointFibre.LoopPoints

/-!
# Tests for the gerbe of square roots on the Grassmannian

* The gerbe lies over the Grassmannian, compatibly with maps of algebras.
* For a connected reductive group and local algebras there is a point of the gerbe over each point
  of the Grassmannian, and two points over it have exactly two morphisms if every unit is a square,
  also as objects of the prestack; every point has base changes.
* Over every algebra two points over one point of the Grassmannian differ by a line with trivial
  square; a root need not be free.
* The isomorphism classes over a point of the curve are the cosets of the arcs in the loops.
* Examples: all points of the trivial group; two trivialisations that no morphism identifies.
-/

noncomputable section

namespace LanglandsStatement.GrassmannianGerbeTests

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat
open scoped MonObj TensorProduct

open FactorisationOperation

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- A point of the Grassmannian of `n + 1` points has `n + 1` labels. -/
theorem label_card (A : RootedGrassmannianPoint k H X n) :
    Nat.card (Label A.point.chain.operation) = n + 1 := by
  rw [A.operation_eq]
  exact Nat.card_fin _

/-- Its operation has exactly one step, and the step goes through every label. -/
theorem one_step (A : RootedGrassmannianPoint k H X n) :
    ∃ a, heckeInputs A.point.chain.operation = {a} ∧ ∀ j, Reaches A.point.chain.operation a j := by
  rw [A.operation_eq]
  refine ⟨(0 : Fin 1), Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩, fun a _ => ?_⟩,
    fun j => ⟨rfl, j, rfl⟩⟩
  exact Subsingleton.elim (α := Fin 1) a 0

/-- Equivariant maps out of a torsor with one value on a section are equal. -/
theorem hom_ext_of_section {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} {m m' : Q.tot ⟶ P.tot}
    (hm : Q.act ≫ m = lift (fst Q.tot G ≫ m) (snd Q.tot G) ≫ P.act)
    (hm' : Q.act ≫ m' = lift (fst Q.tot G ≫ m') (snd Q.tot G) ≫ P.act)
    (s : Y' ⟶ Q.tot) (hs : s ≫ Q.proj = 𝟙 Y') (h : s ≫ m = s ≫ m') : m = m' := by
  let g := Q.isPullback.lift (𝟙 Q.tot) (Q.proj ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have h₁ : g ≫ Q.act = 𝟙 Q.tot := Q.isPullback.lift_fst _ _ _
  have h₂ : g ≫ fst Q.tot G = Q.proj ≫ s := Q.isPullback.lift_snd _ _ _
  have key : ∀ {m : Q.tot ⟶ P.tot}, Q.act ≫ m = lift (fst Q.tot G ≫ m) (snd Q.tot G) ≫ P.act →
      m = lift (Q.proj ≫ s ≫ m) (g ≫ snd Q.tot G) ≫ P.act := by
    intro m hm
    calc m = g ≫ Q.act ≫ m := by rw [← Category.assoc, h₁, Category.id_comp]
      _ = _ := by rw [hm, comp_lift_assoc, reassoc_of% h₂]
  rw [key hm, key hm', h]

/-- Morphisms with one map of algebras have one map of first bundles: the first bundle, with its
trivialisation, has no automorphisms. -/
theorem startMap_eq {A B : RootedGrassmannianPoint k H X n} (f g : RootedGrassmannianPoint.Hom A B)
    (h : f.hom.chain.map = g.hom.chain.map) :
    (RootedGrassmannianPoint.startMap f.hom).hom = (RootedGrassmannianPoint.startMap g.hom).hom :=
  hom_ext_of_section (RootedGrassmannianPoint.startMap f.hom).act_hom
    (RootedGrassmannianPoint.startMap g.hom).act_hom B.frame B.frame_proj
    (f.frame_eq.trans ((congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_congr h)).trans
      g.frame_eq.symm))

/-- A section moved by a point of the group: it is a section, its restriction is the moved
restriction, and moving on by `g⁻¹ * a` moves by `a`. -/
theorem moved_section {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} {f j : Y' ⟶ Y} (e : SchemeTorsor.MapOver f Q P)
    {F : Y' ⟶ Q.tot} {s : Y ⟶ P.tot} (g a : Y ⟶ G) (hF : F ≫ Q.proj = 𝟙 Y')
    (he : F ≫ e.hom = j ≫ s) :
    (lift F (j ≫ g) ≫ Q.act) ≫ Q.proj = 𝟙 Y' ∧
      (lift F (j ≫ g) ≫ Q.act) ≫ e.hom = j ≫ lift s g ≫ P.act ∧
      lift (lift F (j ≫ g) ≫ Q.act) (j ≫ (g⁻¹ * a)) ≫ Q.act = lift F (j ≫ a) ≫ Q.act := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc, hF]
  · rw [Category.assoc, e.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, he, comp_lift_assoc]
  · rw [SchemeTorsor.act, ← Q.action.act_mul, MonObj.comp_mul, GrpObj.comp_inv,
      mul_inv_cancel_left]

/-- The trivialisation of the target of a morphism is the pullback of that of the source: no other
section lies over it. -/
theorem frame_eq_of_hom {A B : RootedGrassmannianPoint k H X n}
    (f : RootedGrassmannianPoint.Hom A B)
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj (B.point.chain.discOn Set.univ)) ⟶
      (B.point.chain.torsor ((ChainPoint.startNode B.isHecke).around Set.univ)).tot}
    (ht : t ≫ (B.point.chain.torsor ((ChainPoint.startNode B.isHecke).around Set.univ)).proj = 𝟙 _)
    (h : t ≫ (RootedGrassmannianPoint.startMap f.hom).hom =
      functionsTestHom X (ChainPoint.pushDiscHom f.hom.chain (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ A.frame) : t = B.frame :=
  (RootedGrassmannianPoint.startMap f.hom).isPullback.hom_ext (h.trans f.frame_eq.symm)
    (ht.trans B.frame_proj.symm)

/-- The identity of the chain is a morphism to the point with another trivialisation only if the two
trivialisations are equal. -/
theorem exists_hom_eq_id_iff (A : RootedGrassmannianPoint k H X n)
    {F : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).tot}
    (hF : F ≫ (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj =
      𝟙 _) :
    (∃ f : RootedGrassmannianPoint.Hom A ⟨A.point, A.operation_eq, F, hF⟩, f.hom = 𝟙 A.point) ↔
      F = A.frame :=
  SatakeTheory.PointFibre.exists_hom_eq_id_iff A hF

/-- A point of the group that moves a section of a torsor to itself is the unit. -/
theorem eq_one_of_lift_act_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Z : Over B}
    {P : SchemeTorsor G Y} {s : Z ⟶ P.tot} {g : Z ⟶ G} (h : lift s g ≫ P.act = s) : g = 1 := by
  have e : lift s g = lift s 1 := P.isPullback.hom_ext (h.trans (P.action.act_one_point s).symm)
    ((lift_fst _ _).trans (lift_fst _ _).symm)
  exact (lift_snd s g).symm.trans ((congrArg (· ≫ snd _ _) e).trans (lift_snd _ _))

/-- Over a non-zero algebra there are functions other than zero on the disc of a point. -/
theorem nontrivial_functions (A : RootedGrassmannianPoint k H X n)
    [Nontrivial A.point.chain.algebra] :
    Nontrivial (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) := by
  obtain ⟨i⟩ : Nonempty (Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact ⟨(0 : Fin (n + 1))⟩
  have : Nontrivial (A.point.chain.discOn Set.univ).algebra := ‹_›
  exact UnpuncturedDisc.nontrivial_functions (Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim) ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩⟩

omit [IsProper X.hom] in
/-- Over a non-zero algebra the multiplicative group has a point for every unit of the field, and it
is the unit only for one. -/
theorem exists_point_ne_one {c : kˣ} (hc : c ≠ 1) (R : CommAlgCat.{u} k) [Nontrivial R] :
    ∃ g : testScheme R ⟶ hopfGroup k (LaurentPolynomial k), g ≠ 1 := by
  let φ : LaurentPolynomial k →ₐ[k] R :=
    AddMonoidAlgebra.lift k R ℤ ((algebraMap k R).toMonoidHom.comp
      ((Units.coeHom k).comp (zpowersHom kˣ c)))
  refine ⟨Spec.mapMulEquiv (.toConv φ), fun hg => hc (Units.ext ?_)⟩
  have h : φ (.T 1) = algebraMap k R (Coalgebra.counit (LaurentPolynomial.T 1)) :=
    (congrArg (fun ψ : WithConv (LaurentPolynomial k →ₐ[k] R) => ψ (.T 1))
      (Spec.mapMulEquiv.injective (hg.trans (map_one Spec.mapMulEquiv).symm))).trans
        (AlgHom.convOne_apply _)
  refine (algebraMap k R).injective (Eq.trans ?_ (h.trans ?_))
  · exact ((AddMonoidAlgebra.lift_single _ _ _).trans (by simp)).symm
  · simp

/-- For the multiplicative group every point over a non-zero algebra has a second trivialisation,
and the identity of the chain is no morphism to the point that it gives. -/
theorem exists_forall_hom_ne_id [CharZero k]
    (A : RootedGrassmannianPoint k (LaurentPolynomial k) X n) [Nontrivial A.point.chain.algebra] :
    ∃ (F : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
        (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).tot)
      (hF : F ≫ (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj =
        𝟙 _),
      ∀ f : RootedGrassmannianPoint.Hom A ⟨A.point, A.operation_eq, F, hF⟩, f.hom ≠ 𝟙 A.point := by
  have : Nontrivial (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) :=
    nontrivial_functions A
  obtain ⟨g, hg⟩ := exists_point_ne_one (c := Units.mk0 (2 : k) two_ne_zero)
    (fun h => by simpa using congrArg Units.val h)
    (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ))
  let P := A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)
  refine ⟨lift A.frame g ≫ P.act, ?_, fun f hf =>
    hg (eq_one_of_lift_act_eq ((exists_hom_eq_id_iff A _).1 ⟨f, hf⟩))⟩
  rw [Category.assoc, SchemeTorsor.act, (A.point.chain.torsor _).act_proj, lift_fst_assoc]
  exact A.frame_proj

/-- **The gerbe lies over the Grassmannian**: a morphism over a map of algebras takes the point of
the Grassmannian to its inverse image. -/
theorem toGrassmannianPoint_eq_map {A B : RootedGrassmannianPoint k H X n}
    (φ : RootedGrassmannianPoint.Hom A B) :
    B.toGrassmannianPoint = A.toGrassmannianPoint.map φ.hom.chain.map :=
  RootedGrassmannianPoint.toGrassmannianPoint_eq_map φ

/-- The points of the curve keep their order in the Grassmannian. -/
theorem toGrassmannianPoint_points (A : RootedGrassmannianPoint k H X n)
    (i : Label A.point.chain.operation) (j : Fin (n + 1)) (h : i.val = j.val) :
    A.toGrassmannianPoint.points j = A.point.chain.points i :=
  (congrFun (AdditionalLemmas.toGrassmannianPoint_points A) j).trans
    (congrArg A.point.chain.points (Fin.ext h.symm))

/-- A morphism carries the point of each label to the point of the same label: the points are
ordered. -/
theorem points_of_hom {A B : RootedGrassmannianPoint k H X n} (f : RootedGrassmannianPoint.Hom A B)
    (i : Label B.point.chain.operation) :
    B.point.chain.points i = testHom f.hom.chain.map ≫
      A.point.chain.points (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := by
  rw [f.hom.chain.points_eq, f.operation_eq]

/-- The trivialised bundle is the one before the run of a root and the other the one after it, so a
root squares to the relative determinant of the trivial bundle and the second one. -/
theorem startNode_inputs_eq_before (A : RootedGrassmannianPoint k H X n)
    (D : RootSet A.point.chain.operation) :
    (ChainPoint.startNode A.isHecke).inputs = D.before.inputs ∧
      (ChainPoint.endNode A.isHecke).inputs = D.after.inputs := by
  obtain ⟨a, ha, -⟩ := one_step A
  have hp := predecessors_eq_empty A.not_precedes D.carrier
  obtain ⟨b, hb⟩ := D.nonempty
  refine ⟨hp.symm, Set.Subset.antisymm (fun c hc => Or.inr ?_)
    (Set.union_subset (hp.symm ▸ Set.empty_subset _) D.subset_heckeInputs)⟩
  exact (ha.le hc).trans (ha.le (D.subset_heckeInputs hb)).symm ▸ hb

/-- A point has the sign automorphism of its root: over the identity of the algebra, of square the
identity, the identity on the chain and minus one on the root. -/
theorem exists_sign_automorphism (A : RootedGrassmannianPoint k H X n) :
    ∃ σ : A ⟶ A, σ.hom.chain.map = 𝟙 _ ∧ σ ≫ σ = 𝟙 A ∧
      ∀ D (h : RootSet.IsComap σ.hom.chain.operation D D) (x : A.point.root D),
        σ.hom.root h x = -x := by
  obtain ⟨f, hc, hf, hneg⟩ := LanglandsTheory.Grassmannian.exists_involution_root_neg A
  exact ⟨f, congrArg ChainPoint.Hom.map hc, hf, hneg⟩

end Points

section TrivialGroup

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {R : CommAlgCat.{u} k}

/-- For the trivial group a point over every tuple, whose bundles are the discs. -/
def trivialPoint (x : Fin (n + 1) → (testScheme R ⟶ X)) : RootedGrassmannianPoint k k X n :=
  TrivialGroupChain.grassmannianPoint x

/-- It lies over the tuple. -/
theorem trivialPoint_points (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    (trivialPoint x).point.chain.algebra = R ∧ ∀ i, (trivialPoint x).point.chain.points i = x i :=
  ⟨rfl, fun _ => rfl⟩

/-- For the trivial group every tuple is a point of the prestack over its algebra, and its base
changes are the tuples over it. -/
theorem exists_grassmannianGerbe_point (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    ∃ a : (grassmannianGerbe k k X n).obj,
      a.obj = trivialPoint x ∧ (grassmannianGerbe k k X n).p.obj a = R :=
  ⟨⟨trivialPoint x, TrivialGroupChain.hasBaseChanges_grassmannianPoint x⟩, rfl, rfl⟩

/-- So every algebra with a tuple carries a point of the prestack, not only the base field. -/
theorem exists_grassmannianGerbe_over (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    ∃ a : (grassmannianGerbe k k X n).obj, (grassmannianGerbe k k X n).p.obj a = R :=
  (exists_grassmannianGerbe_point x).imp fun _ h => h.2

/-- A vector of square one on a free line is a multiple of the generator by a square root of one. -/
theorem exists_sq_eq_one {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M ⊗[R] M →ₗ[R] R) {e c : M} (he : Function.Surjective (LinearMap.toSpanSingleton R M e))
    (h : f (e ⊗ₜ e) = 1) (h' : f (c ⊗ₜ c) = 1) : ∃ r : R, r * r = 1 ∧ c = r • e := by
  obtain ⟨r, rfl⟩ := he c
  exact ⟨r, (TrivialGroupChain.tmul_smul_smul f h r r).symm.trans h', rfl⟩

attribute [local instance] TrivialGroupChain.subsingleton_sectionsOn

/-- An endomorphism sends a generator of unit square of a root to its multiple by a square root
of one. -/
theorem exists_root_generator {A : RootedGrassmannianPoint k k X n} {e : ∀ D, A.point.root D}
    (he : TrivialGroupChain.IsGenerator A e) (φ : A ⟶ A) {D D' : RootSet A.point.chain.operation}
    (h : RootSet.IsComap φ.hom.chain.operation D D') :
    ∃ r : A.point.chain.algebra, r * r = 1 ∧ φ.hom.root h (e D) = r • e D' := by
  obtain ⟨r, hr, hc⟩ := exists_sq_eq_one (TrivialGroupChain.squareForm A D')
    (c := TrivialGroupChain.imageGenerator φ e D') (he D').1.2 (he D').2
    (TrivialGroupChain.isGenerator_image he φ D').2
  exact ⟨r, hr, (TrivialGroupChain.root_eq_imageGenerator φ h).trans hc⟩

/-- Away from characteristic two a rational tuple carries exactly two automorphisms over the
identity: the prestack is a gerbe with the two square roots of one, not the set of tuples. -/
theorem exists_two_automorphisms (x : Fin (n + 1) → (testScheme (CommAlgCat.of k k) ⟶ X))
    (h2 : (2 : k) ≠ 0) :
    ∃ (a : (grassmannianGerbe k k X n).obj) (σ : a ⟶ a),
      (grassmannianGerbe k k X n).p.map σ = 𝟙 _ ∧ σ ≠ 𝟙 a ∧
        ∀ f : a ⟶ a, (grassmannianGerbe k k X n).p.map f = 𝟙 _ → f = 𝟙 a ∨ f = σ := by
  obtain ⟨σ, hσ, -, hr⟩ := exists_sign_automorphism (trivialPoint x)
  let a : (grassmannianGerbe k k X n).obj :=
    ⟨trivialPoint x, TrivialGroupChain.hasBaseChanges_grassmannianPoint x⟩
  have hA := TrivialGroupChain.isTrivialised_grassmannianPoint x
  have he := TrivialGroupChain.isGenerator_grassmannianPoint x
  have hSub := TrivialGroupChain.subsingleton_rootSet (trivialPoint x)
  refine ⟨a, ObjectProperty.homMk σ, hσ, fun e => ?_, fun f hf => ?_⟩
  · obtain ⟨D⟩ : Nonempty (RootSet (trivialPoint x).point.chain.operation) :=
      ⟨⟨{(0 : Fin 1)}, fun _ hc => hc ▸ ⟨rfl, rfl⟩, Set.singleton_nonempty _,
        fun {_ _ c} _ _ _ _ => Subsingleton.elim (α := Fin 1) c 0⟩⟩
    have e' : σ = 𝟙 (trivialPoint x) := congrArg (fun z => z.hom) e
    subst e'
    have hx : (1 : k) = -1 := hr D (RootSet.isComap_id_iff.2 rfl) (1 : k)
    exact h2 (by linear_combination hx)
  · have hroot : ∀ {D D'} (h : RootSet.IsComap f.hom.hom.chain.operation D D'),
        f.hom.hom.root h (1 : k) = (1 : k) ∨ f.hom.hom.root h (1 : k) = (-1 : k) := fun h => by
      obtain ⟨r, hr, e⟩ := exists_root_generator he f.hom h
      have key : ∀ r : k, r * r = 1 → r • (1 : k) = 1 ∨ r • (1 : k) = -1 := fun r hr =>
        (mul_self_eq_one_iff.1 hr).imp (fun h => by rw [h, smul_eq_mul, mul_one])
          fun h => by rw [h, smul_eq_mul, mul_one]
      exact (key r hr).imp (fun h₁ => e.trans h₁) fun h₁ => e.trans h₁
    obtain ⟨D⟩ : Nonempty (RootSet (trivialPoint x).point.chain.operation) :=
      ⟨⟨{(0 : Fin 1)}, fun _ hc => hc ▸ ⟨rfl, rfl⟩, Set.singleton_nonempty _,
        fun {_ _ c} _ _ _ _ => Subsingleton.elim (α := Fin 1) c 0⟩⟩
    have hD : RootSet.IsComap f.hom.hom.chain.operation D D := by
      rw [f.hom.operation_eq, eqToHom_refl]; exact RootSet.isComap_id_iff.2 rfl
    rcases hroot hD with h₁ | h₁
    · refine Or.inl (ObjectProperty.hom_ext _ (TrivialGroupChain.hom_ext hA (fun D => (he D).1.2)
        f.hom (𝟙 _) hf fun D₁ D₂ h h' => ?_))
      obtain rfl : D₁ = D := hSub.elim _ _
      obtain rfl : D₂ = D₁ := hSub.elim _ _
      exact h₁
    · refine Or.inr (ObjectProperty.hom_ext _ (TrivialGroupChain.hom_ext hA (fun D => (he D).1.2)
        f.hom σ (hf.trans hσ.symm) fun D₁ D₂ h h' => ?_))
      obtain rfl : D₁ = D := hSub.elim _ _
      obtain rfl : D₂ = D₁ := hSub.elim _ _
      exact h₁.trans (hr _ h' _).symm

/-- A morphism between points of the trivial group takes each point to that of its label. -/
theorem points_of_hom_trivialPoint {S : CommAlgCat.{u} k} {x : Fin (n + 1) → (testScheme R ⟶ X)}
    {y : Fin (n + 1) → (testScheme S ⟶ X)} (f : trivialPoint x ⟶ trivialPoint y)
    (i : Fin (n + 1)) : y i = testHom f.hom.chain.map ≫ x i :=
  (points_of_hom f i).trans (congrArg (fun j => testHom f.hom.chain.map ≫ x j)
    (labelMap_id (ρ := identity (FactorisationColour.whole n true)) i))

/-- Over every map of algebras there is a morphism to the tuple over it, and two in a row compose
to one over the composite. -/
theorem exists_hom_trivialPoint {S T : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))
    (f : R ⟶ S) (g : S ⟶ T) :
    ∃ (φ : trivialPoint x ⟶ trivialPoint fun i => testHom f ≫ x i)
      (ψ : (trivialPoint fun i => testHom f ≫ x i) ⟶
        trivialPoint fun i => testHom g ≫ testHom f ≫ x i),
      φ.hom.chain.map = f ∧ (φ ≫ ψ).hom.chain.map = f ≫ g := by
  have h : ∀ {R S : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) (f : R ⟶ S),
      ∃ φ : trivialPoint x ⟶ trivialPoint fun i => testHom f ≫ x i, φ.hom.chain.map = f :=
    fun x f => by
    obtain ⟨φ, hφ, -⟩ := TrivialGroupChain.exists_hom
      (TrivialGroupChain.isTrivialised_grassmannianPoint x)
      (TrivialGroupChain.isTrivialised_grassmannianPoint fun i => testHom f ≫ x i)
      (TrivialGroupChain.isGenerator_grassmannianPoint x)
      (TrivialGroupChain.isGenerator_grassmannianPoint fun i => testHom f ≫ x i) f
      fun i => congrArg (fun j => testHom f ≫ x j) (labelMap_id i).symm
    exact ⟨φ, hφ⟩
  obtain ⟨φ, hφ⟩ := h x f
  obtain ⟨ψ, hψ⟩ := h (fun i => testHom f ≫ x i) g
  exact ⟨φ, ψ, hφ, congrArg₂ (· ≫ ·) hφ hψ⟩

/-- No morphism joins two different tuples of rational points. -/
theorem isEmpty_hom_trivialPoint
    {x y : Fin (n + 1) → (testScheme (CommAlgCat.of k k) ⟶ X)} (h : x ≠ y) :
    IsEmpty (trivialPoint x ⟶ trivialPoint y) := by
  refine ⟨fun f => h (funext fun i => ?_)⟩
  have hf : f.hom.chain.map = 𝟙 (CommAlgCat.of k k) :=
    CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)
  refine Eq.trans ?_ (points_of_hom_trivialPoint f i).symm
  exact ((congrArg (· ≫ x i) ((congrArg testHom hf).trans (PuncturedDiscData.testHom_id _))).trans
    (Category.id_comp _)).symm

open MobiusLine in
/-- **A root need not be free**: over the functions on a circle the Möbius line is a root for the
trivial group. -/
theorem exists_root_not_free {X : Over (Spec (CommRingCat.of ℝ))} [IsProper X.hom]
    (x : Fin (n + 1) → (testScheme (CommAlgCat.of ℝ periodic) ⟶ X)) :
    ∃ (A : RootedGrassmannianPoint ℝ ℝ X n) (D : RootSet A.point.chain.operation),
      ¬ Module.Free A.point.chain.algebra (A.point.root D) := by
  let A := trivialPoint x
  obtain ⟨D⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet A
  let _ : Module A.point.chain.algebra mobius := inferInstanceAs (Module periodic mobius)
  let σ : mobius ⊗[A.point.chain.algebra] mobius ≃ₗ[A.point.chain.algebra] A.point.chain.algebra :=
    square
  refine ⟨A.twist mobius σ, D, fun h => not_free ?_⟩
  have h' : Module.Free periodic (mobius ⊗[periodic] periodic) := h
  exact .of_equiv (TensorProduct.rid periodic mobius)

end TrivialGroup

section AllPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- For a connected reductive group on a smooth projective curve every point is a point of the
prestack, over its algebra. -/
theorem exists_grassmannianGerbe_obj (hH : HopfAlgebra.IsReductive k H)
    (A : RootedGrassmannianPoint k H X n) :
    ∃ a : (grassmannianGerbe k H X n).obj,
      a.obj = A ∧ (grassmannianGerbe k H X n).p.obj a = A.point.chain.algebra :=
  ⟨⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩, rfl, rfl⟩

/-- Every point has a base change over each algebra, and the morphisms out of the point over a
further map of algebras factor through it, each in one way. -/
theorem exists_baseChange (hH : HopfAlgebra.IsReductive k H) (A : RootedGrassmannianPoint k H X n)
    {S : CommAlgCat.{u} k} (f : A.point.chain.algebra ⟶ S) :
    ∃ (B : RootedGrassmannianPoint k H X n) (e : S ≅ B.point.chain.algebra)
      (φ : RootedGrassmannianPoint.Hom A B), φ.hom.chain.map = f ≫ e.hom ∧
        ∀ (C : RootedGrassmannianPoint k H X n) (g : B.point.chain.algebra ⟶ C.point.chain.algebra)
          (ψ : RootedGrassmannianPoint.Hom A C), ψ.hom.chain.map = φ.hom.chain.map ≫ g →
            ∃! χ : RootedGrassmannianPoint.Hom B C, χ.hom.chain.map = g ∧
              RootedGrassmannianPoint.Hom.comp φ χ = ψ := by
  have h := LanglandsTheory.Grassmannian.hasBaseChanges_point hH A
  let p := RootedGrassmannianPoint.toAlgebra k H X n
  obtain ⟨B, φ, hφ⟩ := h.1 f
  obtain rfl : p.obj B = S := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ hφ
  obtain rfl : f = p.map φ := @IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ f φ hφ
  refine ⟨B, Iso.refl _, φ, (Category.comp_id _).symm, fun C g ψ hψ => ?_⟩
  have := h.2 B φ
  have hl : p.IsHomLift (p.map φ ≫ g) ψ := by
    rw [show p.map φ ≫ g = p.map ψ from hψ.symm]
    exact IsHomLift.map p ψ
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
    Functor.IsStronglyCocartesian.universal_property p (p.map φ) φ g _ rfl ψ
  refine ⟨χ, ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ g χ hχ).symm, hc⟩,
    fun χ' h' => hu χ' ⟨?_, h'.2⟩⟩
  rw [← h'.1]
  exact IsHomLift.map p χ'

/-- **Over a rational point of the curve the isomorphism classes are the cosets of the arcs in the
loops**: every loop gives a point, two loops give points with a morphism exactly when they differ by
an arc on the right, and there are no other points. -/
theorem exists_points_hom_iff (hH : HopfAlgebra.IsReductive k H)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ A : LoopGroup k H k → RootedGrassmannianPoint k H X 0,
      (∀ g, ∃ e : CommAlgCat.of k k ≅ (A g).point.chain.algebra,
        ∀ i, testHom e.hom ≫ x = (A g).point.chain.points i) ∧
      (∀ g h, Nonempty (RootedGrassmannianPoint.Hom (A g) (A h)) ↔
        ∃ a, g * ArcGroup.toLoopGroup k H k a = h) ∧
      ∀ (B : RootedGrassmannianPoint k H X 0) (e : CommAlgCat.of k k ≅ B.point.chain.algebra),
        (∀ i, testHom e.hom ≫ x = B.point.chain.points i) →
          ∃ g, Nonempty (RootedGrassmannianPoint.Hom (A g) B) :=
  SatakeTheory.PointFibre.exists_points_hom_iff hH x

/-- **The gerbe over the Grassmannian**: for any number of points and a local algebra in which every
unit is a square there is a point of the gerbe over each point of the Grassmannian, and any two over
it have exactly two morphisms, as the square roots of a line. -/
theorem exists_over_point_and_natCard_hom (hH : HopfAlgebra.IsReductive k H) {R : CommAlgCat.{u} k}
    [IsLocalRing R] (hR : ∀ c : R, IsUnit c → IsSquare c)
    (B : GrassmannianPoint X (hopfGroup k H) (Fin (n + 1)) R) :
    (∃ (A : RootedGrassmannianPoint k H X n) (e : A.point.chain.algebra ≅ R),
        A.toGrassmannianPoint.map e.hom = B) ∧
      ∀ (A A' : RootedGrassmannianPoint k H X n) (e : A.point.chain.algebra ≅ R)
        (e' : A'.point.chain.algebra ≅ R), A.toGrassmannianPoint.map e.hom = B →
          A'.toGrassmannianPoint.map e'.hom = B →
            Nat.card {φ : A ⟶ A' // φ.hom.chain.map = e.hom ≫ e'.inv} = 2 :=
  ⟨RootedGrassmannianPoint.exists_toGrassmannianPoint hH B, fun _ _ e e' h h' =>
    RootedGrassmannianPoint.natCard_hom_of_map_eq hH hR e e' (h.trans h'.symm)⟩

open Classical in
/-- **The morphisms of the prestack keep the trivialisation**: two of its objects have exactly two
morphisms if they lie over one point of the Grassmannian, and none otherwise. -/
theorem natCard_grassmannianGerbe_hom (hH : HopfAlgebra.IsReductive k H) {R : CommAlgCat.{u} k}
    [IsLocalRing R] (hR : ∀ c : R, IsUnit c → IsSquare c) {a b : (grassmannianGerbe k H X n).obj}
    (e : (grassmannianGerbe k H X n).p.obj a ≅ R) (e' : (grassmannianGerbe k H X n).p.obj b ≅ R) :
    Nat.card {φ : a ⟶ b // (grassmannianGerbe k H X n).p.map φ = e.hom ≫ e'.inv} =
      if a.obj.toGrassmannianPoint.map e.hom = b.obj.toGrassmannianPoint.map e'.hom
        then 2 else 0 := by
  split_ifs with h
  · rw [← RootedGrassmannianPoint.natCard_hom_of_map_eq hH hR e e' h]
    exact Nat.card_congr ⟨fun φ => ⟨φ.1.hom, φ.2⟩, fun φ => ⟨ObjectProperty.homMk φ.1, φ.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  · have hom_imp {A B : RootedGrassmannianPoint k H X n} (φ : A ⟶ B) (e : A.point.chain.algebra ≅ R)
        (e' : B.point.chain.algebra ≅ R) (hφ : φ.hom.chain.map = e.hom ≫ e'.inv) :
        A.toGrassmannianPoint.map e.hom = B.toGrassmannianPoint.map e'.hom := by
      rw [toGrassmannianPoint_eq_map φ, hφ, GrassmannianPoint.map_map, Category.assoc,
        e'.inv_hom_id, Category.comp_id]
    exact @Nat.card_of_isEmpty _ ⟨fun φ => h (hom_imp φ.1.hom e e' φ.2)⟩

/-- **Over every algebra two points of the gerbe over one point of the Grassmannian differ by a line
with trivial square**, as two square roots of a line: the second root is to be multiplied by it. -/
theorem exists_hom_twist (hH : HopfAlgebra.IsReductive k H) {A B : RootedGrassmannianPoint k H X n}
    {f : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (h : B.toGrassmannianPoint = A.toGrassmannianPoint.map f) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module B.point.chain.algebra L)
      (σ : L ⊗[B.point.chain.algebra] L ≃ₗ[B.point.chain.algebra] B.point.chain.algebra)
      (φ : A ⟶ B.twist L σ), φ.hom.chain.map = f :=
  RootedGrassmannianPoint.exists_hom_twist hH h

/-- Multiplying the root by such a line gives an isomorphic point, over the identity of the bundles,
exactly if the line has an element of square one. -/
theorem exists_hom_twist_iff (hH : HopfAlgebra.IsReductive k H)
    (A : RootedGrassmannianPoint k H X n) {L : Type u} [AddCommGroup L]
    [Module A.point.chain.algebra L]
    (σ : L ⊗[A.point.chain.algebra] L ≃ₗ[A.point.chain.algebra] A.point.chain.algebra) :
    (∃ φ : A ⟶ A.twist L σ, φ.hom.chain = ChainPoint.Hom.id A.point.chain) ↔
      ∃ a, σ (a ⊗ₜ a) = 1 :=
  RootedGrassmannianPoint.exists_hom_twist_iff hH A σ

end AllPoints

end LanglandsStatement.GrassmannianGerbeTests

end
