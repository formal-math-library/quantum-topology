import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ComplementaryLemmas.TorusCharacters
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Commuting pairs in compact Lie groups

The flat `G`-bundles on a torus `S¹ × S¹` are given by the pairs of commuting elements of `G`, up to
conjugation. For a torus `T` these are the homomorphisms from the characters of `T` to `S¹ × S¹`.

## Main definitions and results

* `ComplementaryLemmas.CommutingPairs.commutingPairs`: the pairs of commuting elements up to conjugation, a
  functor on compact Lie groups.
* `ComplementaryLemmas.CommutingPairs.torusPairs`: the pairs in a torus.
* `ComplementaryLemmas.CommutingPairs.isPullback_commutingPairs`: the pairs in a kernel.
* `ComplementaryLemmas.CommutingPairs.groupObject`: an abelian group, as an abelian group object of the
  nerve of the category of sets.
-/

universe v u

open CategoryTheory Opposite SSet

noncomputable section

namespace ComplementaryLemmas.CommutingPairs

section Nerve

open Limits Simplicial

/-- Isomorphic functors have naturally equivalent nerves. -/
theorem areEquivalentFunctors_nerveMap {J D : Type u} [Category.{v} J] [Category.{v} D]
    {F G : J ⥤ D} (α : F ≅ G) : InfinityCat.AreEquivalentFunctors (nerveMap F) (nerveMap G) := by
  obtain ⟨i⟩ := (InfinityCat.isInvertibleEdge_mapSimplex_nerveHomotopy α.hom).nonempty_invStruct
  have e₁ : ((ihom (nerve J)).obj (nerve D)).δ 1
      (InfinityCat.mapSimplex (InfinityCat.nerveHomotopy α.hom)) = diagramVertex (nerveMap F) := by
    rw [InfinityCat.δ_one_mapSimplex, InfinityCat.ι₀_nerveHomotopy]; rfl
  have e₀ : ((ihom (nerve J)).obj (nerve D)).δ 0
      (InfinityCat.mapSimplex (InfinityCat.nerveHomotopy α.hom)) = diagramVertex (nerveMap G) := by
    rw [InfinityCat.δ_zero_mapSimplex, InfinityCat.ι₁_nerveHomotopy]; rfl
  unfold InfinityCat.AreEquivalentFunctors
  rw [← e₁, ← e₀]
  exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct i)⟩

/-- The nerve of a functor that preserves finite products preserves them. -/
theorem preservesFiniteProducts_nerveMap {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']
    (G : D ⥤ D') [Limits.PreservesFiniteProducts G] :
    SSet.PreservesFiniteProducts (nerveMap G) := by
  have := JoyalHorn.quasicategory_op (S := nerve D)
  have := JoyalHorn.quasicategory_op (S := nerve D')
  intro K _ _ p c hc
  have e : opFunctor.map (nerveMap G) =
      (nerveOppositeIso D).inv ≫ nerveMap G.op ≫ (nerveOppositeIso D').hom :=
    (Iso.eq_inv_comp _).2 rfl
  obtain ⟨c₁, a₁, l₁, h₁⟩ :=
    ((InfinityCat.isEquivalence_of_isIso (nerveOppositeIso D).inv).mapsToColimit_iff c).2 hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits G.op).2
    (preservesFiniteCoproducts_op G) K _ c₁ h₁
  obtain ⟨c₃, a₃, l₃, h₃⟩ :=
    ((InfinityCat.isEquivalence_of_isIso (nerveOppositeIso D').hom).mapsToColimit_iff c₂).2 h₂
  rw [e, MapsToColimit, ← Category.assoc, ← Category.assoc]
  exact ⟨c₃, by rw [a₃, a₂, a₁]; rfl, by
    rw [l₃, l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₃⟩

end Nerve

/-- The functor `Λ ↦ Hom(Λ, E)` on lattices, for an abelian group `E`. -/
def latticeHom (E : AddCommGrpCat.{0}) : AbLattice.{0}ᵒᵖ ⥤ Type :=
  (ObjectProperty.ι _).op ⋙ yoneda.obj E

instance (E : AddCommGrpCat.{0}) : Limits.PreservesFiniteProducts (latticeHom E) := by
  let ι : AbLattice.{0} ⥤ AddCommGrpCat.{0} := ObjectProperty.ι _
  have : ι.Additive := { map_add := rfl }
  have : Limits.PreservesFiniteCoproducts ι :=
    ⟨fun _ => Limits.preservesCoproductsOfShape_of_preservesBiproductsOfShape _⟩
  exact inferInstanceAs (Limits.PreservesFiniteProducts (ι.op ⋙ yoneda.obj E))

/-- An abelian group `E`, as an abelian group object `Λ ↦ Hom(Λ, E)` of sets. -/
def groupObject (E : AddCommGrpCat.{0}) : AbelianGroupObject (nerve (Type : Type 1)) where
  toMap := nerveMap (latticeHom E)
  isProduct := preservesFiniteProducts_nerveMap.{0, 1} _

/-- A subgroup of every compact Lie group that is preserved by homomorphisms. -/
structure SubgroupFamily where
  /-- The subgroup of `G`. -/
  subgroup (G : CompactLieGroupCat) : Subgroup G.carrier
  map_mem {G H : CompactLieGroupCat} (f : G.carrier →ₜ* H.carrier) {x : G.carrier} :
    x ∈ subgroup G → f x ∈ subgroup H

variable (S : SubgroupFamily)

/-- The pairs of commuting elements of the subgroup of `G`. -/
@[ext]
structure CommutingPair (G : CompactLieGroupCat) where
  /-- The first element. -/
  fst : G.carrier
  /-- The second element. -/
  snd : G.carrier
  fst_mem : fst ∈ S.subgroup G
  snd_mem : snd ∈ S.subgroup G
  comm : fst * snd = snd * fst

variable {S}

/-- The image of a commuting pair. -/
@[simps]
def CommutingPair.map {G H : CompactLieGroupCat} (f : G.carrier →ₜ* H.carrier)
    (x : CommutingPair S G) : CommutingPair S H where
  fst := f x.fst
  snd := f x.snd
  fst_mem := S.map_mem f x.fst_mem
  snd_mem := S.map_mem f x.snd_mem
  comm := by rw [← map_mul, x.comm, map_mul]

/-- The pairs `x` and `y` are conjugate in `G`. -/
def CommutingPair.Conj {G : CompactLieGroupCat} (x y : CommutingPair S G) : Prop :=
  ∃ g : G.carrier, y.fst = g⁻¹ * x.fst * g ∧ y.snd = g⁻¹ * x.snd * g

theorem CommutingPair.Conj.map {G H : CompactLieGroupCat} (f : G.carrier →ₜ* H.carrier)
    {x y : CommutingPair S G} (h : x.Conj y) : (x.map f).Conj (y.map f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨f g, by simp [h₁], by simp [h₂]⟩

variable (S)

/-- The pairs of commuting elements, up to conjugation. -/
def commutingPairs : CompactLieGroupCat ⥤ Type where
  obj G := Quot (CommutingPair.Conj (S := S) (G := G))
  map f := ↾Quot.map (CommutingPair.map f) fun _ _ h => h.map f
  map_id G := by
    ext x
    induction x using Quot.ind with | _ x
    rfl
  map_comp f g := by
    ext x
    induction x using Quot.ind with | _ x
    rfl

/-- Conjugate homomorphisms have the same effect. -/
theorem commutingPairs_map_eq {G H : CompactLieGroupCat} {f g : G ⟶ H}
    (h : CompactLieGroupCat.conjugacyRel f g) :
    (commutingPairs S).map f = (commutingPairs S).map g := by
  obtain ⟨k, hk⟩ := h
  ext x
  induction x using Quot.ind with | _ x
  exact Quot.sound ⟨k, hk _, hk _⟩

/-- The homomorphism from the characters to `S¹ × S¹` given by two elements. -/
def pairHom {T : Type} [Group T] [TopologicalSpace T] (a b : T) :
    Additive (PontryaginDual T) →+ Additive (Circle × Circle) :=
  MonoidHom.toAdditive
    { toFun := fun χ => (χ a, χ b)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem bijective_pairHom {T : Type} [Group T] [TopologicalSpace T] {n : ℕ}
    (e : T ≃ₜ* (Fin n → Circle)) : Function.Bijective fun x : T × T => pairHom x.1 x.2 := by
  have hb := TorusCharacters.bijective_evalHom e
  refine ⟨fun x y h => Prod.ext (hb.1 (AddMonoidHom.ext fun χ => ?_))
    (hb.1 (AddMonoidHom.ext fun χ => ?_)), fun φ => ?_⟩
  · exact congrArg (fun z : Additive (Circle × Circle) => Additive.ofMul z.toMul.1)
      (DFunLike.congr_fun h χ)
  · exact congrArg (fun z : Additive (Circle × Circle) => Additive.ofMul z.toMul.2)
      (DFunLike.congr_fun h χ)
  · obtain ⟨a, ha⟩ := hb.2 ((MonoidHom.toAdditive (MonoidHom.fst Circle Circle)).comp φ)
    obtain ⟨b, hb⟩ := hb.2 ((MonoidHom.toAdditive (MonoidHom.snd Circle Circle)).comp φ)
    exact ⟨(a, b), AddMonoidHom.ext fun χ => congrArg Additive.ofMul
      (Prod.ext (congrArg Additive.toMul (DFunLike.congr_fun ha χ))
        (congrArg Additive.toMul (DFunLike.congr_fun hb χ)))⟩

variable {S}

theorem mul_comm_of_isTorus {T : CompactLieGroupCat} (hT : TorusCharacters.IsTorus T)
    (x y : T.carrier) : x * y = y * x := by
  obtain ⟨n, ⟨e⟩⟩ := hT
  exact e.injective (by rw [map_mul, map_mul, _root_.mul_comm])

/-- In a commutative group conjugate pairs are equal. -/
theorem CommutingPair.Conj.eq {G : CompactLieGroupCat} (hG : ∀ x y : G.carrier, x * y = y * x)
    {x y : CommutingPair S G} (h : x.Conj y) : x = y := by
  obtain ⟨g, h₁, h₂⟩ := h
  rw [hG, mul_inv_cancel_left] at h₁ h₂
  exact CommutingPair.ext h₁.symm h₂.symm

/-- The group of complex points of an elliptic curve, a product of two circles. -/
abbrev circlePairs : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (Additive (Circle × Circle))

/-- The homomorphism from the characters of a torus given by a pair of its elements. -/
def torusPairHom {T : CompactLieGroupCat} (hT : TorusCharacters.IsTorus T) :
    (commutingPairs S).obj T → (AddCommGrpCat.of (Additive (PontryaginDual T.carrier)) ⟶
      circlePairs) :=
  Quot.lift (fun x => AddCommGrpCat.ofHom (pairHom x.fst x.snd)) fun _ _ h => by
    rw [h.eq (mul_comm_of_isTorus hT)]

theorem bijective_torusPairHom {T : CompactLieGroupCat} (hT : TorusCharacters.IsTorus T)
    (hS : S.subgroup T = ⊤) : Function.Bijective (torusPairHom (S := S) hT) := by
  obtain ⟨n, ⟨e⟩⟩ := id hT
  refine ⟨fun x y h => ?_, fun φ => ?_⟩
  · induction x using Quot.ind with | _ x
    induction y using Quot.ind with | _ y
    have := (bijective_pairHom e).1 (a₁ := (x.fst, x.snd)) (a₂ := (y.fst, y.snd))
      (congrArg AddCommGrpCat.Hom.hom h)
    exact congrArg (Quot.mk _)
      (CommutingPair.ext (congrArg Prod.fst this) (congrArg Prod.snd this))
  · obtain ⟨x, hx⟩ := (bijective_pairHom e).2 φ.hom
    exact ⟨Quot.mk _ ⟨x.1, x.2, hS ▸ Subgroup.mem_top _, hS ▸ Subgroup.mem_top _,
      mul_comm_of_isTorus hT _ _⟩, congrArg AddCommGrpCat.ofHom hx⟩

/-- The pairs of elements of a torus `T` are the homomorphisms from the characters of `T` to
`S¹ × S¹`. -/
def torusPairs (hS : ∀ T, TorusCharacters.IsTorus T → S.subgroup T = ⊤) :
    TorusCharacters.IsTorus.ι ⋙ commutingPairs S ≅
      TorusCharacters.characters ⋙ latticeHom circlePairs :=
  NatIso.ofComponents (fun T => Equiv.toIso (Equiv.ofBijective _
    (bijective_torusPairHom T.property (hS _ T.property)))) fun f => by
      ext x
      induction x using Quot.ind with | _ x
      rfl

/-- All the elements of every group. -/
def SubgroupFamily.all : SubgroupFamily where
  subgroup _ := ⊤
  map_mem _ _ _ := Subgroup.mem_top _

/-- In a commutative group the pairs up to conjugation are the pairs. -/
def pairElements {G : CompactLieGroupCat} (hG : ∀ x y : G.carrier, x * y = y * x) :
    (commutingPairs S).obj G → G.carrier × G.carrier :=
  Quot.lift (fun x => (x.fst, x.snd)) fun _ _ h => by rw [h.eq hG]

theorem pairElements_injective {G : CompactLieGroupCat} (hG : ∀ x y : G.carrier, x * y = y * x) :
    Function.Injective (pairElements (S := S) hG) := fun x y h => by
  induction x using Quot.ind with | _ x
  induction y using Quot.ind with | _ y
  exact congrArg (Quot.mk _) (CommutingPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem pairElements_map {G H : CompactLieGroupCat} (f : G.carrier →ₜ* H.carrier)
    (hG : ∀ x y : G.carrier, x * y = y * x) (hH : ∀ x y : H.carrier, x * y = y * x)
    (x : (commutingPairs S).obj G) :
    pairElements hH ((commutingPairs S).map (show G ⟶ H from f) x) =
      (f (pairElements hG x).1, f (pairElements hG x).2) := by
  induction x using Quot.ind with | _ x
  rfl

/-- The pairs of elements of the kernel of a homomorphism of commutative groups are the kernel of
the map of pairs. -/
theorem isPullback_commutingPairs {G T T' P : CompactLieGroupCat} {i : G.carrier →ₜ* T.carrier}
    {f : T.carrier →ₜ* T'.carrier} (p : G ⟶ P) (e : P ⟶ T')
    (w : (show G ⟶ T from i) ≫ (show T ⟶ T' from f) = p ≫ e)
    (hT : ∀ x y : T.carrier, x * y = y * x) (hP : Subsingleton P.carrier)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : ∀ x, f x = 1 ↔ x ∈ Set.range i) :
    IsPullback ((commutingPairs .all).map (show G ⟶ T from i)) ((commutingPairs .all).map p)
      ((commutingPairs .all).map (show T ⟶ T' from f)) ((commutingPairs .all).map e) := by
  have hT' : ∀ x y : T'.carrier, x * y = y * x := fun x y => by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, hT, map_mul]
  have hG : ∀ x y : G.carrier, x * y = y * x := fun x y => hi (by rw [map_mul, map_mul, hT])
  have hP' : Subsingleton ((commutingPairs .all).obj P) :=
    ⟨fun x y => pairElements_injective (fun _ _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, w]
  · have h₁ := congrArg (pairElements hT) hxy.1
    rw [pairElements_map i hG, pairElements_map i hG] at h₁
    exact pairElements_injective hG
      (Prod.ext (hi (congrArg Prod.fst h₁)) (hi (congrArg Prod.snd h₁)))
  · have h₁ := congrArg (pairElements hT') hxy
    have h₂ : ∀ z : P.carrier, (show P.carrier →ₜ* T'.carrier from e) z = 1 := fun z => by
      rw [Subsingleton.elim z 1, map_one]
    rw [pairElements_map f hT, pairElements_map e fun _ _ => Subsingleton.elim _ _, h₂, h₂] at h₁
    obtain ⟨a, ha⟩ := (h _).1 (congrArg Prod.fst h₁)
    obtain ⟨b, hb⟩ := (h _).1 (congrArg Prod.snd h₁)
    refine ⟨Quot.mk _ ⟨a, b, Subgroup.mem_top _, Subgroup.mem_top _, hG _ _⟩,
      pairElements_injective hT ?_, Subsingleton.elim _ _⟩
    exact Prod.ext ha hb

end ComplementaryLemmas.CommutingPairs

end
