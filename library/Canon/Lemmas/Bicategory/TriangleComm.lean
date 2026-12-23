/-
2-cells of a bicategory over an object.
-/
import Canon.Lemmas.Bicategory.Whitehead

/-!
# 2-cells over an object

Let `z` be an object of a bicategory. An object over `z` is a 1-cell `x : a ⟶ z`, and a 1-cell over
`z` is a triangle `u ≫ y ≅ x`. A 2-cell between two 1-cells over `z` lies over `z` when it commutes
with the triangles (`TriangleComm`). This relation is closed under the operations of a bicategory,
and pseudofunctors and transformations respect it. If `y` is an equivalence, there is exactly one
2-cell over `z` (`TriangleComm.existsUnique`). So every diagram of 2-cells over `z` commutes.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d z : B}

/-- The 2-cell `t` between 1-cells over `z` lies over `z`: it commutes with the triangles. -/
def TriangleComm {x : a ⟶ z} {y : b ⟶ z} {u u' : a ⟶ b} (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x)
    (t : u ⟶ u') : Prop :=
  t ▷ y ≫ n'.hom = n.hom

/-- The triangle of a composite. -/
def compTri {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z} {u : a ⟶ b} {v : b ⟶ c} (n : u ≫ y ≅ x)
    (m : v ≫ w ≅ y) : (u ≫ v) ≫ w ≅ x :=
  α_ u v w ≪≫ whiskerLeftIso u m ≪≫ n

/-- A triangle with its ends replaced along isomorphisms. -/
def conjTri {x x' : a ⟶ z} {y y' : b ⟶ z} {u : a ⟶ b} (n : u ≫ y ≅ x) (i : x ≅ x') (j : y ≅ y') :
    u ≫ y' ≅ x' :=
  whiskerLeftIso u j.symm ≪≫ n ≪≫ i

namespace TriangleComm

variable {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z} {w₀ : d ⟶ z} {u u' u'' : a ⟶ b} {v v' : b ⟶ c}
  {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {n'' : u'' ≫ y ≅ x} {m : v ≫ w ≅ y} {m' : v' ≫ w ≅ y}

/-- Identities lie over `z`. -/
theorem refl (n : u ≫ y ≅ x) : TriangleComm n n (𝟙 u) := by
  simp [TriangleComm]

/-- Composites lie over `z`. -/
theorem comp {t : u ⟶ u'} {t' : u' ⟶ u''} (h : TriangleComm n n' t) (h' : TriangleComm n' n'' t') :
    TriangleComm n n'' (t ≫ t') := by
  unfold TriangleComm at *
  rw [comp_whiskerRight, Category.assoc, h', h]

/-- Inverses lie over `z`. -/
theorem inv {t : u ≅ u'} (h : TriangleComm n n' t.hom) : TriangleComm n' n t.inv := by
  unfold TriangleComm at *
  rw [← h, inv_hom_whiskerRight_assoc]

/-- Whiskerings on the left lie over `z`. -/
theorem whiskerLeft (n : u ≫ y ≅ x) {t : v ⟶ v'} (h : TriangleComm m m' t) :
    TriangleComm (compTri n m) (compTri n m') (u ◁ t) := by
  unfold TriangleComm at *
  simp [compTri, ← h]

/-- Whiskerings on the right lie over `z`. -/
theorem whiskerRight {t : u ⟶ u'} (h : TriangleComm n n' t) (m : v ≫ w ≅ y) :
    TriangleComm (compTri n m) (compTri n' m) (t ▷ v) := by
  unfold TriangleComm at *
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom, ← h]
  rw [associator_naturality_left_assoc, whisker_exchange_assoc]

/-- Associators lie over `z`. -/
theorem associator_hom {r : c ⟶ d} (n : u ≫ y ≅ x) (m : v ≫ w ≅ y) (l : r ≫ w₀ ≅ w) :
    TriangleComm (compTri (compTri n m) l) (compTri n (compTri m l)) (α_ u v r).hom := by
  simp [TriangleComm, compTri]

/-- Inverse associators lie over `z`. -/
theorem associator_inv {r : c ⟶ d} (n : u ≫ y ≅ x) (m : v ≫ w ≅ y) (l : r ≫ w₀ ≅ w) :
    TriangleComm (compTri n (compTri m l)) (compTri (compTri n m) l) (α_ u v r).inv :=
  inv (associator_hom n m l)

/-- Left unitors lie over `z`. -/
theorem leftUnitor_hom (n : u ≫ y ≅ x) : TriangleComm (compTri (λ_ x) n) n (λ_ u).hom := by
  simp [TriangleComm, compTri]

/-- Inverse left unitors lie over `z`. -/
theorem leftUnitor_inv (n : u ≫ y ≅ x) : TriangleComm n (compTri (λ_ x) n) (λ_ u).inv :=
  inv (leftUnitor_hom n)

/-- Right unitors lie over `z`. -/
theorem rightUnitor_hom (n : u ≫ y ≅ x) : TriangleComm (compTri n (λ_ y)) n (ρ_ u).hom := by
  simp [TriangleComm, compTri]

/-- Inverse right unitors lie over `z`. -/
theorem rightUnitor_inv (n : u ≫ y ≅ x) : TriangleComm n (compTri n (λ_ y)) (ρ_ u).inv :=
  inv (rightUnitor_hom n)

/-- A 2-cell lies over `z` if and only if it does so for isomorphic ends. -/
theorem conjTri_iff {x' : a ⟶ z} {y' : b ⟶ z} {t : u ⟶ u'} (i : x ≅ x') (j : y ≅ y') :
    TriangleComm (conjTri n i j) (conjTri n' i j) t ↔ TriangleComm n n' t := by
  unfold TriangleComm
  simp only [conjTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← whisker_exchange_assoc]
  constructor
  · intro h
    rw [← cancel_epi (u ◁ j.inv), ← cancel_mono i.hom, Category.assoc, Category.assoc,
      Category.assoc]
    exact h
  · intro h
    rw [← h, Category.assoc]

/-- A composite of triangles with its ends replaced along isomorphisms. -/
theorem _root_.CategoryTheory.Bicategory.compTri_conjTri {x' : a ⟶ z} {y' : b ⟶ z} {w' : c ⟶ z}
    (n : u ≫ y ≅ x) (m : v ≫ w ≅ y) (i : x ≅ x') (j : y ≅ y') (k : w ≅ w') :
    compTri (conjTri n i j) (conjTri m j k) = conjTri (compTri n m) i k := by
  ext
  simp [compTri, conjTri]

/-- A 2-cell between composites of triangles lies over `z` for isomorphic ends. -/
theorem comp_conjTri {b' : B} {y₂ : b' ⟶ z} {u₂ : a ⟶ b'} {v₂ : b' ⟶ c} {n₂ : u₂ ≫ y₂ ≅ x}
    {m₂ : v₂ ≫ w ≅ y₂} {t : u ≫ v ⟶ u₂ ≫ v₂} (h : TriangleComm (compTri n m) (compTri n₂ m₂) t)
    {x' : a ⟶ z} {y' : b ⟶ z} {y₂' : b' ⟶ z} {w' : c ⟶ z} (i : x ≅ x') (j : y ≅ y')
    (j₂ : y₂ ≅ y₂') (k : w ≅ w') :
    TriangleComm (compTri (conjTri n i j) (conjTri m j k))
      (compTri (conjTri n₂ i j₂) (conjTri m₂ j₂ k)) t := by
  rwa [compTri_conjTri, compTri_conjTri, conjTri_iff]

/-- If the end of the target is an equivalence, there is exactly one 2-cell over `z`. -/
theorem existsUnique (hy : Bicategory.IsEquivalence y) (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x) :
    ∃! t : u ⟶ u', TriangleComm n n' t := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hy
  have : (postcomp a y).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence a).isEquivalence_functor
  obtain ⟨t, ht⟩ := (postcomp a y).map_surjective (n.hom ≫ n'.inv)
  replace ht : t ▷ y = n.hom ≫ n'.inv := ht
  refine ⟨t, by simp [TriangleComm, ht], fun t' ht' => (postcomp a y).map_injective ?_⟩
  exact ((Iso.eq_comp_inv n').2 ht').trans ht.symm

/-- Two 2-cells over `z` between the same 1-cells are equal. -/
theorem unique (hy : Bicategory.IsEquivalence y) {t t' : u ⟶ u'} (h : TriangleComm n n' t)
    (h' : TriangleComm n n' t') : t = t' :=
  (existsUnique hy n n').unique h h'

/-- If the end of the target is an equivalence, there is an invertible 2-cell over `z`. -/
theorem exists_iso (hy : Bicategory.IsEquivalence y) (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x) :
    ∃ t : u ≅ u', TriangleComm n n' t.hom := by
  obtain ⟨t, ht, -⟩ := existsUnique hy n n'
  obtain ⟨t', ht', -⟩ := existsUnique hy n' n
  exact ⟨⟨t, t', unique hy (ht.comp ht') (refl n), unique hy (ht'.comp ht) (refl n')⟩, ht⟩

end TriangleComm

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The image of a triangle, with a 1-cell `p` out of the image of its top. -/
def mapTri (T : A ⥤ᵖ C) {a b o : A} {x : a ⟶ o} {y : b ⟶ o} {u : a ⟶ b} (n : u ≫ y ≅ x) {z : C}
    (p : T.obj o ⟶ z) : T.map u ≫ T.map y ≫ p ≅ T.map x ≫ p :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((T.mapComp u y).symm ≪≫ T.map₂Iso n) p

variable (T : A ⥤ᵖ C) {a b c o : A} {x : a ⟶ o} {y : b ⟶ o} {w : c ⟶ o} {u u' : a ⟶ b}
  {v : b ⟶ c} {z : C} (p : T.obj o ⟶ z)

/-- The image of a 2-cell over an object lies over an object. -/
theorem map₂_triangleComm {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {t : u ⟶ u'}
    (h : TriangleComm n n' t) : TriangleComm (T.mapTri n p) (T.mapTri n' p) (T.map₂ t) := by
  unfold TriangleComm at *
  simp only [mapTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    comp_whiskerRight, ← h, PrelaxFunctor.map₂_comp, T.map₂_whisker_right, Category.assoc]
  simp

/-- The comparison of identities lies over an object. -/
theorem mapId_triangleComm (x : a ⟶ o) :
    TriangleComm (T.mapTri (λ_ x) p) (λ_ (T.map x ≫ p)) (T.mapId a).hom := by
  simp [TriangleComm, mapTri, T.map₂_left_unitor]

/-- The comparison of composites lies over an object. -/
theorem mapComp_triangleComm (n : u ≫ y ≅ x) (m : v ≫ w ≅ y) :
    TriangleComm (T.mapTri (compTri n m) p) (compTri (T.mapTri n p) (T.mapTri m p))
      (T.mapComp u v).hom := by
  simp only [TriangleComm, mapTri, compTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, T.map₂_associator,
    T.map₂_whisker_left]
  simp

/-- The image of a triangle under a composite of pseudofunctors. -/
theorem mapTri_comp {E : Type u₃} [Bicategory.{w₃, v₃} E] (S : A ⥤ᵖ C) (T : C ⥤ᵖ E)
    (n : u ≫ y ≅ x) {z : E} (p : T.obj (S.obj o) ⟶ z) :
    (S.comp T).mapTri n p = T.mapTri ((S.mapComp u y).symm ≪≫ S.map₂Iso n) p := by
  ext
  change (α_ _ _ _).inv ≫ (((T.mapComp _ _).inv ≫ T.map₂ (S.mapComp u y).inv) ≫
    T.map₂ (S.map₂ n.hom)) ▷ p = (α_ _ _ _).inv ≫ ((T.mapComp _ _).inv ≫
      T.map₂ ((S.mapComp u y).inv ≫ S.map₂ n.hom)) ▷ p
  rw [T.map₂_comp, Category.assoc]

/-- The image of a triangle with another 1-cell at its top. -/
theorem mapTri_whisker {o' : A} {k : o ⟶ o'} {x' : a ⟶ o'} {y' : b ⟶ o'} (n : u ≫ y ≅ x)
    (i : x ≫ k ≅ x') (j : y ≫ k ≅ y') (p : T.obj o' ⟶ z) :
    T.mapTri (whiskerLeftIso u j.symm ≪≫ (α_ u y k).symm ≪≫ whiskerRightIso n k ≪≫ i) p =
      conjTri (T.mapTri n (T.map k ≫ p)) (T.mapTri i p) (T.mapTri j p) := by
  ext
  simp only [mapTri, conjTri, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, Whitehead.map₂_associator_inv' T,
    T.map₂_whisker_left,
    T.map₂_whisker_right]
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {T T' : A ⥤ᵖ C}

/-- The triangle of a component of a transformation, from a triangle at one object. -/
def appTri (θ : StrongTrans T T') {o : A} {z : C} {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z}
    (ω : θ.app o ≫ q ≅ p) {a : A} (x : a ⟶ o) : θ.app a ≫ T'.map x ≫ q ≅ T.map x ≫ p :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality x).symm q ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (T.map x) ω

/-- The naturality cells of a transformation lie over an object. -/
theorem naturality_triangleComm (θ : StrongTrans T T') {o : A} {z : C} {p : T.obj o ⟶ z}
    {q : T'.obj o ⟶ z} (ω : θ.app o ≫ q ≅ p) {a b : A} {x : a ⟶ o} {y : b ⟶ o} {u : a ⟶ b}
    (n : u ≫ y ≅ x) :
    TriangleComm (compTri (T.mapTri n p) (θ.appTri ω y)) (compTri (θ.appTri ω x) (T'.mapTri n q))
      (θ.naturality u).hom := by
  have h : θ.app a ◁ (T'.mapComp u y).inv ≫ θ.app a ◁ T'.map₂ n.hom ≫ (θ.naturality x).inv =
      (α_ _ _ _).inv ≫ (θ.naturality u).inv ▷ T'.map y ≫ (α_ _ _ _).hom ≫
        T.map u ◁ (θ.naturality y).inv ≫ (α_ _ _ _).inv ≫ (T.mapComp u y).inv ▷ θ.app o ≫
          T.map₂ n.hom ▷ θ.app o := by
    rw [← cancel_mono (θ.naturality x).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [θ.naturality_naturality n.hom, θ.naturality_comp_hom]
    simp
  simp only [TriangleComm, mapTri, compTri, appTri, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (θ.naturality u).hom ▷ (T'.map y ≫ q) ⊗≫
          (θ.app a ◁ (T'.mapComp u y).inv ≫ θ.app a ◁ T'.map₂ n.hom ≫
            (θ.naturality x).inv) ▷ q ⊗≫ T.map x ◁ ω.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((θ.naturality u).hom ≫ (θ.naturality u).inv) ▷ (T'.map y ≫ q) ⊗≫
          T.map u ◁ (θ.naturality y).inv ▷ q ⊗≫ (T.mapComp u y).inv ▷ (θ.app o ≫ q) ⊗≫
          (T.map₂ n.hom ▷ (θ.app o ≫ q) ≫ T.map x ◁ ω.hom) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ T.map u ◁ (θ.naturality y).inv ▷ q ⊗≫
          ((T.mapComp u y).inv ▷ (θ.app o ≫ q) ≫ T.map (u ≫ y) ◁ ω.hom) ⊗≫
          T.map₂ n.hom ▷ p ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

end CategoryTheory.Pseudofunctor.StrongTrans
