/-
From the identities of the bistellar moves to the local identities of the state sum.
-/
import Canon.Lemmas.DouglasReutter.Locality.Choices
import Canon.Lemmas.DouglasReutter.Locality.FromIdentities.Peel

/-!
# The local identities of the state sum

The identities of the three bistellar moves of Douglas and Reutter are statements about products
of 10j symbols, contracted over complete families of representatives.  They give the local
identities of the state sum for the orders in which they are stated: a labelling that fits on the
common boundary is a choice of simple objects, simple 1-morphisms and basis vectors there, and
the sum over the labellings inside is the iterated sum of the identity.

* `DouglasReutter.Locality.isLocalIdentity_of_identityThreeThree`: the (3,3) move.
* `DouglasReutter.Locality.isLocalIdentity_of_identityTwoFour`: the (2,4) move.
* `DouglasReutter.Locality.isLocalIdentity_of_identityOneFive`: the (1,5) move.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal Moves

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

section Values

variable {ω : Palette M} {o₀₁ o₀₂ o₀₃ o₀₄ o₁₂ o₁₃ o₁₄ o₂₃ o₂₄ o₃₄ : B}
  {t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂} {t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃} {t₀₁₄ : ω.hom o₀₁ o₁₄ o₀₄}
  {t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃} {t₀₂₄ : ω.hom o₀₂ o₂₄ o₀₄} {t₀₃₄ : ω.hom o₀₃ o₃₄ o₀₄}
  {t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃} {t₁₂₄ : ω.hom o₁₂ o₂₄ o₁₄} {t₁₃₄ : ω.hom o₁₃ o₃₄ o₁₄}
  {t₂₃₄ : ω.hom o₂₃ o₃₄ o₂₄}
  (c₀ : Fin (Module.finrank k (assocLeft M t₁₂₃.1 t₁₃₄.1 ⟶ assocRight M t₂₃₄.1 t₁₂₄.1)))
  (c₁ : Fin (Module.finrank k (assocLeft M t₀₂₃.1 t₀₃₄.1 ⟶ assocRight M t₂₃₄.1 t₀₂₄.1)))
  (c₂ : Fin (Module.finrank k (assocLeft M t₀₁₃.1 t₀₃₄.1 ⟶ assocRight M t₁₃₄.1 t₀₁₄.1)))
  (c₃ : Fin (Module.finrank k (assocLeft M t₀₁₂.1 t₀₂₄.1 ⟶ assocRight M t₁₂₄.1 t₀₁₄.1)))
  (c₄ : Fin (Module.finrank k (assocLeft M t₀₁₂.1 t₀₂₃.1 ⟶ assocRight M t₁₂₃.1 t₀₁₃.1)))

/-- The weight of a fitting positive 4-simplex. -/
theorem pentWeight_pos :
    pentWeight h S true
      ![Label.ofTet (ω := ω) ⟨o₁₂, o₂₃, o₃₄, o₁₃, o₂₄, o₁₄, t₁₂₃, t₁₃₄, t₂₃₄, t₁₂₄⟩ c₀,
        Label.ofTet ⟨o₀₂, o₂₃, o₃₄, o₀₃, o₂₄, o₀₄, t₀₂₃, t₀₃₄, t₂₃₄, t₀₂₄⟩ c₁,
        Label.ofTet ⟨o₀₁, o₁₃, o₃₄, o₀₃, o₁₄, o₀₄, t₀₁₃, t₀₃₄, t₁₃₄, t₀₁₄⟩ c₂,
        Label.ofTet ⟨o₀₁, o₁₂, o₂₄, o₀₂, o₁₄, o₀₄, t₀₁₂, t₀₂₄, t₁₂₄, t₀₁₄⟩ c₃,
        Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ c₄] =
      posValue h S t₀₁₂.1 t₁₂₃.1 t₂₃₄.1 t₀₁₃.1 t₀₂₃.1 t₁₂₄.1 t₁₃₄.1 t₀₁₄.1 t₀₂₄.1 t₀₃₄.1
        (homBasis h _ _ c₄) (homBasis h _ _ c₂) (homBasis h _ _ c₀) (homDual h S _ _ c₃)
        (homDual h S _ _ c₁) :=
  pentWeight_eq h S true ⟨o₀₁, o₀₂, o₀₃, o₀₄, o₁₂, o₁₃, o₁₄, o₂₃, o₂₄, o₃₄, t₀₁₂, t₀₁₃, t₀₁₄,
    t₀₂₃, t₀₂₄, t₀₃₄, t₁₂₃, t₁₂₄, t₁₃₄, t₂₃₄⟩ c₀ c₁ c₂ c₃ c₄ rfl

/-- The weight of a fitting negative 4-simplex. -/
theorem pentWeight_neg :
    pentWeight h S false
      ![Label.ofTet (ω := ω) ⟨o₁₂, o₂₃, o₃₄, o₁₃, o₂₄, o₁₄, t₁₂₃, t₁₃₄, t₂₃₄, t₁₂₄⟩ c₀,
        Label.ofTet ⟨o₀₂, o₂₃, o₃₄, o₀₃, o₂₄, o₀₄, t₀₂₃, t₀₃₄, t₂₃₄, t₀₂₄⟩ c₁,
        Label.ofTet ⟨o₀₁, o₁₃, o₃₄, o₀₃, o₁₄, o₀₄, t₀₁₃, t₀₃₄, t₁₃₄, t₀₁₄⟩ c₂,
        Label.ofTet ⟨o₀₁, o₁₂, o₂₄, o₀₂, o₁₄, o₀₄, t₀₁₂, t₀₂₄, t₁₂₄, t₀₁₄⟩ c₃,
        Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ c₄] =
      negValue h S t₀₁₂.1 t₁₂₃.1 t₂₃₄.1 t₀₁₃.1 t₀₂₃.1 t₁₂₄.1 t₁₃₄.1 t₀₁₄.1 t₀₂₄.1 t₀₃₄.1
        (homBasis h _ _ c₁) (homBasis h _ _ c₃) (homDual h S _ _ c₀) (homDual h S _ _ c₂)
        (homDual h S _ _ c₄) :=
  pentWeight_eq h S false ⟨o₀₁, o₀₂, o₀₃, o₀₄, o₁₂, o₁₃, o₁₄, o₂₃, o₂₄, o₃₄, t₀₁₂, t₀₁₃, t₀₁₄,
    t₀₂₃, t₀₂₄, t₀₃₄, t₁₂₃, t₁₂₄, t₁₃₄, t₂₃₄⟩ c₀ c₁ c₂ c₃ c₄ rfl

end Values

section Peel

variable {ω : Palette M} {V : Type*} [LinearOrder V] {R : Choice ω V} {σ : Finset V → ℤˣ}
  {D : Finset (Finset V)} {f : Finset V → Label ω k}

/-- A 4-simplex contributes its weight. -/
theorem complexSum_insert_pent {x y z u v : V} (hxy : x < y) (hyz : y < z) (hzu : z < u)
    (huv : u < v) (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z, u, v}) :
    complexSum h S R σ (insert {x, y, z, u, v} D) f =
      pentWeight h S (decide (σ {x, y, z, u, v} = 1))
        ![f {y, z, u, v}, f {x, z, u, v}, f {x, y, u, v}, f {x, y, z, v}, f {x, y, z, u}] *
        complexSum h S R σ D f := by
  have := hxy.trans hyz
  have := hyz.trans hzu
  have := hzu.trans huv
  have := hxy.trans (hyz.trans hzu)
  have := hyz.trans (hzu.trans huv)
  have := hxy.trans (hyz.trans (hzu.trans huv))
  rw [complexSum_insert_unlabelled h S (Or.inr (by simp [ne_of_lt, *])) hD,
    weight_quint h S R σ f hxy hyz hzu huv]

end Peel

section Boundary

variable {ω : Palette M} {R : Choice ω (Fin 6)} {f : Finset (Fin 6) → Label ω k}
  {A : Finset (Fin 6)}
  (hf : ∀ s ∈ boundaryFaces A Aᶜ, s.card ≤ 4 → weight h S R 1 f s ≠ 0)

include hf

/-- An edge of the common boundary carries an object of the choice. -/
private theorem edge_label (x y : Fin 6) (hxy : x ≠ y := by decide)
    (hs : {x, y} ∈ boundaryFaces A Aᶜ := by decide +kernel) :
    ∃ (O : B) (hO : O ∈ R.obj {x, y}), f {x, y} = Label.ofObj R hO :=
  exists_edge_label h S R 1 f (Finset.card_pair hxy)
    (hf _ hs (by rw [Finset.card_pair hxy]; omega))

/-- A triangle of the common boundary carries a 1-morphism between the objects of its edges. -/
private theorem tri_label {x y z : Fin 6} {O X Y : B} {hO : O ∈ R.obj {x, y}}
    {hX : X ∈ R.obj {y, z}} {hY : Y ∈ R.obj {x, z}} (ha : f {x, y} = Label.ofObj R hO)
    (hb : f {y, z} = Label.ofObj R hX) (hc : f {x, z} = Label.ofObj R hY)
    (hxy : x < y := by decide) (hyz : y < z := by decide)
    (hs : {x, y, z} ∈ boundaryFaces A Aᶜ := by decide +kernel) :
    ∃ g : ω.hom O X Y, f {x, y, z} = Label.ofTri g :=
  exists_tri_label h S R 1 f hxy hyz ha hb hc (hf _ hs (Finset.card_le_three.trans (by omega)))

/-- A tetrahedron of the common boundary carries the state of its triangles with an index. -/
private theorem tet_label {x y z u : Fin 6} {o₀₁ o₁₂ o₂₃ o₀₂ o₁₃ o₀₃ : B}
    {t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃} {t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃}
    {t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃} {t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂}
    (h₀ : f {y, z, u} = Label.ofTri t₁₂₃) (h₁ : f {x, z, u} = Label.ofTri t₀₂₃)
    (h₂ : f {x, y, u} = Label.ofTri t₀₁₃) (h₃ : f {x, y, z} = Label.ofTri t₀₁₂)
    (hxy : x < y := by decide) (hyz : y < z := by decide) (hzu : z < u := by decide)
    (hs : {x, y, z, u} ∈ boundaryFaces A Aᶜ := by decide +kernel) :
    ∃ i, f {x, y, z, u} =
      Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ i :=
  exists_tet_label h S R 1 f hxy hyz hzu h₀ h₁ h₂ h₃ (hf _ hs Finset.card_le_four)

end Boundary

section Interior

variable {ω : Palette M} {R : Choice ω (Fin 6)} {σ : Finset (Fin 6) → ℤˣ}
  {D : Finset (Finset (Fin 6))} {f : Finset (Fin 6) → Label ω k}

/-- The representatives on a triangle as a complete family. -/
private noncomputable abbrev triFamily (hR : R.IsComplete) (x y z : Fin 6) {A X Y : B}
    (hA : A ∈ R.obj {x, y}) (hX : X ∈ R.obj {y, z}) (hY : Y ∈ R.obj {x, z})
    (hxy : x < y := by decide) (hyz : y < z := by decide) :
    Moves.HomFamily (M.tensorObj A X) Y :=
  hR.homFamily hxy hyz hA hX hY

/-- One step of the iterated sum at an edge. -/
private theorem edge_sum (hR : R.IsComplete) (x y : Fin 6) {he : ({x, y} : Finset (Fin 6)).card = 2}
    {F : Fin (hR.objFamily he).card → k}
    (H : ∀ i, complexSum h S R σ D
      (Function.update f {x, y} (Label.ofObj R (hR.objFamily_mem he i))) = F i)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y} := by decide) :
    complexSum h S R σ (insert {x, y} D) f = ∑ i : Fin (hR.objFamily he).card,
      (h.simpleDim S ⟨(hR.objFamily he).obj i, (hR.objFamily he).isSimple i⟩)⁻¹ * F i := by
  rw [complexSum_insert_edge h S hR he hD]
  exact Finset.sum_congr rfl fun i _ => by rw [H]

/-- One step of the iterated sum at a triangle. -/
private theorem tri_sum (hR : R.IsComplete) (x y z : Fin 6) {A X Y : B} (hA : A ∈ R.obj {x, y})
    (hX : X ∈ R.obj {y, z}) (hY : Y ∈ R.obj {x, z}) {hxy : x < y} {hyz : y < z}
    {F : Fin (hR.homFamily hxy hyz hA hX hY).card → k}
    (H : ∀ i, complexSum h S R σ D (Function.update f {x, y, z}
      (Label.ofTri (hR.homLabel hxy hyz hA hX hY i))) = F i)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z} := by decide)
    (ha : f {x, y} = Label.ofObj R hA :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (hb : f {y, z} = Label.ofObj R hX :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (hc : f {x, z} = Label.ofObj R hY :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *]) :
    complexSum h S R σ (insert {x, y, z} D) f =
      ∑ i : Fin (hR.homFamily hxy hyz hA hX hY).card,
        h.dim S ((hR.homFamily hxy hyz hA hX hY).hom i) * F i := by
  rw [complexSum_insert_tri h S hR hxy hyz ha hb hc hD]
  exact Finset.sum_congr rfl fun i _ => by rw [H]

/-- One step of the iterated sum at a tetrahedron: a contraction. -/
private theorem tet_sum (x y z u : Fin 6) {o₀₁ o₁₂ o₂₃ o₀₂ o₁₃ o₀₃ : B}
    (t₁₂₃ : ω.hom o₁₂ o₂₃ o₁₃) (t₀₂₃ : ω.hom o₀₂ o₂₃ o₀₃)
    (t₀₁₃ : ω.hom o₀₁ o₁₃ o₀₃) (t₀₁₂ : ω.hom o₀₁ o₁₂ o₀₂)
    {Φ : (assocLeft M t₀₁₂.1 t₀₂₃.1 ⟶ assocRight M t₁₂₃.1 t₀₁₃.1) →
      (assocRight M t₁₂₃.1 t₀₁₃.1 ⟶ assocLeft M t₀₁₂.1 t₀₂₃.1) → k}
    (H : ∀ i, complexSum h S R σ D (Function.update f {x, y, z, u}
        (Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ i)) =
      Φ (homBasis h _ _ i) (homDual h S _ _ i))
    (hxy : x < y := by decide) (hyz : y < z := by decide) (hzu : z < u := by decide)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z, u} := by decide)
    (h₀ : f {y, z, u} = Label.ofTri t₁₂₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₁ : f {x, z, u} = Label.ofTri t₀₂₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₂ : f {x, y, u} = Label.ofTri t₀₁₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₃ : f {x, y, z} = Label.ofTri t₀₁₂ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *]) :
    complexSum h S R σ (insert {x, y, z, u} D) f =
      contraction h S (assocLeft M t₀₁₂.1 t₀₂₃.1) (assocRight M t₁₂₃.1 t₀₁₃.1) Φ :=
  (complexSum_insert_tet h S hxy hyz hzu h₀ h₁ h₂ h₃ hD).trans
    (Finset.sum_congr rfl fun i _ => H i)

end Interior

/-- **The identity of the (3,3) move is the local identity at `135`.** -/
theorem isLocalIdentity_of_identityThreeThree (hI : Moves.IdentityThreeThree h S) :
    IsLocalIdentity h S {1, 3, 5} := by
  intro ρ R hR f hf
  obtain ⟨o01, m01, e01⟩ := edge_label h S hf 0 1
  obtain ⟨o02, m02, e02⟩ := edge_label h S hf 0 2
  obtain ⟨o03, m03, e03⟩ := edge_label h S hf 0 3
  obtain ⟨o04, m04, e04⟩ := edge_label h S hf 0 4
  obtain ⟨o05, m05, e05⟩ := edge_label h S hf 0 5
  obtain ⟨o12, m12, e12⟩ := edge_label h S hf 1 2
  obtain ⟨o13, m13, e13⟩ := edge_label h S hf 1 3
  obtain ⟨o14, m14, e14⟩ := edge_label h S hf 1 4
  obtain ⟨o15, m15, e15⟩ := edge_label h S hf 1 5
  obtain ⟨o23, m23, e23⟩ := edge_label h S hf 2 3
  obtain ⟨o24, m24, e24⟩ := edge_label h S hf 2 4
  obtain ⟨o25, m25, e25⟩ := edge_label h S hf 2 5
  obtain ⟨o34, m34, e34⟩ := edge_label h S hf 3 4
  obtain ⟨o35, m35, e35⟩ := edge_label h S hf 3 5
  obtain ⟨o45, m45, e45⟩ := edge_label h S hf 4 5
  obtain ⟨g012, e012⟩ := tri_label h S hf e01 e12 e02
  obtain ⟨g013, e013⟩ := tri_label h S hf e01 e13 e03
  obtain ⟨g014, e014⟩ := tri_label h S hf e01 e14 e04
  obtain ⟨g015, e015⟩ := tri_label h S hf e01 e15 e05
  obtain ⟨g023, e023⟩ := tri_label h S hf e02 e23 e03
  obtain ⟨g025, e025⟩ := tri_label h S hf e02 e25 e05
  obtain ⟨g034, e034⟩ := tri_label h S hf e03 e34 e04
  obtain ⟨g035, e035⟩ := tri_label h S hf e03 e35 e05
  obtain ⟨g045, e045⟩ := tri_label h S hf e04 e45 e05
  obtain ⟨g123, e123⟩ := tri_label h S hf e12 e23 e13
  obtain ⟨g124, e124⟩ := tri_label h S hf e12 e24 e14
  obtain ⟨g125, e125⟩ := tri_label h S hf e12 e25 e15
  obtain ⟨g134, e134⟩ := tri_label h S hf e13 e34 e14
  obtain ⟨g145, e145⟩ := tri_label h S hf e14 e45 e15
  obtain ⟨g234, e234⟩ := tri_label h S hf e23 e34 e24
  obtain ⟨g235, e235⟩ := tri_label h S hf e23 e35 e25
  obtain ⟨g245, e245⟩ := tri_label h S hf e24 e45 e25
  obtain ⟨g345, e345⟩ := tri_label h S hf e34 e45 e35
  obtain ⟨i0123, e0123⟩ := tet_label h S hf e123 e023 e013 e012
  obtain ⟨i0125, e0125⟩ := tet_label h S hf e125 e025 e015 e012
  obtain ⟨i0134, e0134⟩ := tet_label h S hf e134 e034 e014 e013
  obtain ⟨i0145, e0145⟩ := tet_label h S hf e145 e045 e015 e014
  obtain ⟨i0235, e0235⟩ := tet_label h S hf e235 e035 e025 e023
  obtain ⟨i0345, e0345⟩ := tet_label h S hf e345 e045 e035 e034
  obtain ⟨i1234, e1234⟩ := tet_label h S hf e234 e134 e124 e123
  obtain ⟨i1245, e1245⟩ := tet_label h S hf e245 e145 e125 e124
  obtain ⟨i2345, e2345⟩ := tet_label h S hf e345 e245 e235 e234
  rw [show interiorFaces ({1, 3, 5} : Finset (Fin 6)) {1, 3, 5}ᶜ =
      [{1, 3, 5}, {0, 1, 3, 5}, {1, 2, 3, 5}, {1, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 1, 3, 4, 5},
      {0, 1, 2, 3, 5}].foldr insert ∅ by decide +kernel,
    show interiorFaces ({1, 3, 5} : Finset (Fin 6))ᶜ {1, 3, 5} =
      [{0, 2, 4}, {0, 1, 2, 4}, {0, 2, 3, 4}, {0, 2, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 2, 4, 5},
      {0, 1, 2, 3, 4}].foldr insert ∅ by decide +kernel]
  simp only [List.foldr]
  have hs {e : Finset (Fin 6)} {A : B} (hA : A ∈ R.obj e) : IsSimple A :=
    ρ.isSimple_of_mem (R.obj_subset e hA)
  have ht {A X Y : B} (g : ρ.hom A X Y) : Simple g.1 := ρ.simple_of_mem g.2
  refine Eq.trans ?_ (Eq.trans (hI
    (hs m01) (hs m02) (hs m03) (hs m04) (hs m05) (hs m12) (hs m13) (hs m14) (hs m15) (hs m23)
    (hs m24) (hs m25) (hs m34) (hs m35) (hs m45) g012.1 (ht g012) g013.1 (ht g013)
    g014.1 (ht g014) g015.1 (ht g015) g023.1 (ht g023) g025.1 (ht g025) g034.1 (ht g034)
    g035.1 (ht g035) g045.1 (ht g045) g123.1 (ht g123) g124.1 (ht g124) g125.1 (ht g125)
    g134.1 (ht g134) g145.1 (ht g145) g234.1 (ht g234) g235.1 (ht g235) g245.1 (ht g245)
    g345.1 (ht g345) (homBasis h _ _ i0123) (homDual h S _ _ i0125) (homBasis h _ _ i0134)
    (homBasis h _ _ i0145) (homDual h S _ _ i0235) (homDual h S _ _ i0345) (homBasis h _ _ i1234)
    (homBasis h _ _ i1245) (homBasis h _ _ i2345)
    (triFamily hR 1 3 5 m13 m35 m15)
    (triFamily hR 0 2 4 m02 m24 m04)) ?_)
  · refine tri_sum h S hR 1 3 5 m13 m35 m15 fun j135 => ?_
    refine tet_sum h S 0 1 3 5 (hR.homLabel _ _ _ _ _ j135) g035 g015 g013 fun i0135 => ?_
    refine tet_sum h S 1 2 3 5 g235 (hR.homLabel _ _ _ _ _ j135) g125 g123 fun i1235 => ?_
    refine tet_sum h S 1 3 4 5 g345 g145 (hR.homLabel _ _ _ _ _ j135) g134 fun i1345 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one, ← mul_assoc]
    simp (disch := decide) only [Function.update_self, Function.update_of_ne, decide_eq_true,
      e0123, e0125, e0134, e0145, e0235, e0345, e1234, e1245, e2345]
    simp only [pentWeight_pos]
    rfl
  · symm
    refine tri_sum h S hR 0 2 4 m02 m24 m04 fun j024 => ?_
    refine tet_sum h S 0 1 2 4 g124 (hR.homLabel _ _ _ _ _ j024) g014 g012 fun i0124 => ?_
    refine tet_sum h S 0 2 3 4 g234 g034 (hR.homLabel _ _ _ _ _ j024) g023 fun i0234 => ?_
    refine tet_sum h S 0 2 4 5 g245 g045 g025 (hR.homLabel _ _ _ _ _ j024) fun i0245 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one, ← mul_assoc]
    simp (disch := decide) only [Function.update_self, Function.update_of_ne, decide_eq_true,
      e0123, e0125, e0134, e0145, e0235, e0345, e1234, e1245, e2345]
    simp only [pentWeight_pos]
    rfl

/-- **The identity of the (2,4) move is the local identity at `0135`.** -/
theorem isLocalIdentity_of_identityTwoFour (hI : Moves.IdentityTwoFour h S) :
    IsLocalIdentity h S {0, 1, 3, 5} := by
  intro ρ R hR f hf
  obtain ⟨o01, m01, e01⟩ := edge_label h S hf 0 1
  obtain ⟨o02, m02, e02⟩ := edge_label h S hf 0 2
  obtain ⟨o03, m03, e03⟩ := edge_label h S hf 0 3
  obtain ⟨o04, m04, e04⟩ := edge_label h S hf 0 4
  obtain ⟨o05, m05, e05⟩ := edge_label h S hf 0 5
  obtain ⟨o12, m12, e12⟩ := edge_label h S hf 1 2
  obtain ⟨o13, m13, e13⟩ := edge_label h S hf 1 3
  obtain ⟨o14, m14, e14⟩ := edge_label h S hf 1 4
  obtain ⟨o15, m15, e15⟩ := edge_label h S hf 1 5
  obtain ⟨o23, m23, e23⟩ := edge_label h S hf 2 3
  obtain ⟨o25, m25, e25⟩ := edge_label h S hf 2 5
  obtain ⟨o34, m34, e34⟩ := edge_label h S hf 3 4
  obtain ⟨o35, m35, e35⟩ := edge_label h S hf 3 5
  obtain ⟨o45, m45, e45⟩ := edge_label h S hf 4 5
  obtain ⟨g012, e012⟩ := tri_label h S hf e01 e12 e02
  obtain ⟨g013, e013⟩ := tri_label h S hf e01 e13 e03
  obtain ⟨g014, e014⟩ := tri_label h S hf e01 e14 e04
  obtain ⟨g015, e015⟩ := tri_label h S hf e01 e15 e05
  obtain ⟨g023, e023⟩ := tri_label h S hf e02 e23 e03
  obtain ⟨g025, e025⟩ := tri_label h S hf e02 e25 e05
  obtain ⟨g034, e034⟩ := tri_label h S hf e03 e34 e04
  obtain ⟨g035, e035⟩ := tri_label h S hf e03 e35 e05
  obtain ⟨g045, e045⟩ := tri_label h S hf e04 e45 e05
  obtain ⟨g123, e123⟩ := tri_label h S hf e12 e23 e13
  obtain ⟨g125, e125⟩ := tri_label h S hf e12 e25 e15
  obtain ⟨g134, e134⟩ := tri_label h S hf e13 e34 e14
  obtain ⟨g135, e135⟩ := tri_label h S hf e13 e35 e15
  obtain ⟨g145, e145⟩ := tri_label h S hf e14 e45 e15
  obtain ⟨g235, e235⟩ := tri_label h S hf e23 e35 e25
  obtain ⟨g345, e345⟩ := tri_label h S hf e34 e45 e35
  obtain ⟨i0123, e0123⟩ := tet_label h S hf e123 e023 e013 e012
  obtain ⟨i0125, e0125⟩ := tet_label h S hf e125 e025 e015 e012
  obtain ⟨i0134, e0134⟩ := tet_label h S hf e134 e034 e014 e013
  obtain ⟨i0145, e0145⟩ := tet_label h S hf e145 e045 e015 e014
  obtain ⟨i0235, e0235⟩ := tet_label h S hf e235 e035 e025 e023
  obtain ⟨i0345, e0345⟩ := tet_label h S hf e345 e045 e035 e034
  obtain ⟨i1235, e1235⟩ := tet_label h S hf e235 e135 e125 e123
  obtain ⟨i1345, e1345⟩ := tet_label h S hf e345 e145 e135 e134
  rw [show interiorFaces ({0, 1, 3, 5} : Finset (Fin 6)) {0, 1, 3, 5}ᶜ =
      [{0, 1, 3, 5}, {0, 1, 3, 4, 5}, {0, 1, 2, 3, 5}].foldr insert ∅ by decide +kernel,
    show interiorFaces ({0, 1, 3, 5} : Finset (Fin 6))ᶜ {0, 1, 3, 5} =
      [{2, 4}, {0, 2, 4}, {1, 2, 4}, {2, 3, 4}, {2, 4, 5}, {0, 1, 2, 4}, {0, 2, 3, 4},
      {0, 2, 4, 5}, {1, 2, 3, 4}, {1, 2, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 2, 3, 4, 5},
      {0, 1, 2, 4, 5}, {0, 1, 2, 3, 4}].foldr insert ∅ by decide +kernel]
  simp only [List.foldr]
  have hs {e : Finset (Fin 6)} {A : B} (hA : A ∈ R.obj e) : IsSimple A :=
    ρ.isSimple_of_mem (R.obj_subset e hA)
  have ht {A X Y : B} (g : ρ.hom A X Y) : Simple g.1 := ρ.simple_of_mem g.2
  refine Eq.trans ?_ (Eq.trans (hI
    (hs m01) (hs m02) (hs m03) (hs m04) (hs m05) (hs m12) (hs m13) (hs m14) (hs m15) (hs m23)
    (hs m25) (hs m34) (hs m35) (hs m45) g012.1 (ht g012) g013.1 (ht g013) g014.1 (ht g014)
    g015.1 (ht g015) g023.1 (ht g023) g025.1 (ht g025) g034.1 (ht g034) g035.1 (ht g035)
    g045.1 (ht g045) g123.1 (ht g123) g125.1 (ht g125) g134.1 (ht g134) g135.1 (ht g135)
    g145.1 (ht g145) g235.1 (ht g235) g345.1 (ht g345) (homBasis h _ _ i0123)
    (homDual h S _ _ i0125) (homBasis h _ _ i0134) (homBasis h _ _ i0145) (homDual h S _ _ i0235)
    (homDual h S _ _ i0345) (homBasis h _ _ i1235) (homBasis h _ _ i1345)
    (hR.objFamily (e := {2, 4}) rfl)
    (fun i24 => triFamily hR 0 2 4 m02 (hR.objFamily_mem _ i24) m04)
    (fun i24 => triFamily hR 1 2 4 m12 (hR.objFamily_mem _ i24) m14)
    (fun i24 => triFamily hR 2 3 4 m23 m34 (hR.objFamily_mem _ i24))
    (fun i24 => triFamily hR 2 4 5 (hR.objFamily_mem _ i24) m45 m25)) ?_)
  · refine tet_sum h S 0 1 3 5 g135 g035 g015 g013 fun i0135 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one]
    simp (disch := decide) only [Function.update_self, Function.update_of_ne, decide_eq_true,
      e0123, e0125, e0134, e0145, e0235, e0345, e1235, e1345]
    simp only [pentWeight_pos]
  · symm
    refine edge_sum h S hR 2 4 fun i24 => ?_
    refine tri_sum h S hR 0 2 4 m02 (hR.objFamily_mem _ i24) m04 fun j024 => ?_
    refine tri_sum h S hR 1 2 4 m12 (hR.objFamily_mem _ i24) m14 fun j124 => ?_
    refine tri_sum h S hR 2 3 4 m23 m34 (hR.objFamily_mem _ i24) fun j234 => ?_
    refine tri_sum h S hR 2 4 5 (hR.objFamily_mem _ i24) m45 m25 fun j245 => ?_
    refine tet_sum h S 0 1 2 4 (hR.homLabel _ _ _ _ _ j124) (hR.homLabel _ _ _ _ _ j024) g014 g012
      fun i0124 => ?_
    refine tet_sum h S 0 2 3 4 (hR.homLabel _ _ _ _ _ j234) g034 (hR.homLabel _ _ _ _ _ j024) g023
      fun i0234 => ?_
    refine tet_sum h S 0 2 4 5 (hR.homLabel _ _ _ _ _ j245) g045 g025 (hR.homLabel _ _ _ _ _ j024)
      fun i0245 => ?_
    refine tet_sum h S 1 2 3 4 (hR.homLabel _ _ _ _ _ j234) g134 (hR.homLabel _ _ _ _ _ j124) g123
      fun i1234 => ?_
    refine tet_sum h S 1 2 4 5 (hR.homLabel _ _ _ _ _ j245) g145 g125 (hR.homLabel _ _ _ _ _ j124)
      fun i1245 => ?_
    refine tet_sum h S 2 3 4 5 g345 (hR.homLabel _ _ _ _ _ j245) g235 (hR.homLabel _ _ _ _ _ j234)
      fun i2345 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one, ← mul_assoc]
    simp (disch := decide) only [Function.update_self, Function.update_of_ne, decide_eq_true,
      decide_eq_false, e0123, e0125, e0134, e0145, e0235, e0345, e1235, e1345]
    simp only [pentWeight_pos, pentWeight_neg]
    rfl

/-- **The identity of the (1,5) move is the local identity at `01235`.** -/
theorem isLocalIdentity_of_identityOneFive (hI : Moves.IdentityOneFive h S) :
    IsLocalIdentity h S {0, 1, 2, 3, 5} := by
  intro ρ R hR f hf
  obtain ⟨o01, m01, e01⟩ := edge_label h S hf 0 1
  obtain ⟨o02, m02, e02⟩ := edge_label h S hf 0 2
  obtain ⟨o03, m03, e03⟩ := edge_label h S hf 0 3
  obtain ⟨o05, m05, e05⟩ := edge_label h S hf 0 5
  obtain ⟨o12, m12, e12⟩ := edge_label h S hf 1 2
  obtain ⟨o13, m13, e13⟩ := edge_label h S hf 1 3
  obtain ⟨o15, m15, e15⟩ := edge_label h S hf 1 5
  obtain ⟨o23, m23, e23⟩ := edge_label h S hf 2 3
  obtain ⟨o25, m25, e25⟩ := edge_label h S hf 2 5
  obtain ⟨o35, m35, e35⟩ := edge_label h S hf 3 5
  obtain ⟨g012, e012⟩ := tri_label h S hf e01 e12 e02
  obtain ⟨g013, e013⟩ := tri_label h S hf e01 e13 e03
  obtain ⟨g015, e015⟩ := tri_label h S hf e01 e15 e05
  obtain ⟨g023, e023⟩ := tri_label h S hf e02 e23 e03
  obtain ⟨g025, e025⟩ := tri_label h S hf e02 e25 e05
  obtain ⟨g035, e035⟩ := tri_label h S hf e03 e35 e05
  obtain ⟨g123, e123⟩ := tri_label h S hf e12 e23 e13
  obtain ⟨g125, e125⟩ := tri_label h S hf e12 e25 e15
  obtain ⟨g135, e135⟩ := tri_label h S hf e13 e35 e15
  obtain ⟨g235, e235⟩ := tri_label h S hf e23 e35 e25
  obtain ⟨i0123, e0123⟩ := tet_label h S hf e123 e023 e013 e012
  obtain ⟨i0125, e0125⟩ := tet_label h S hf e125 e025 e015 e012
  obtain ⟨i0135, e0135⟩ := tet_label h S hf e135 e035 e015 e013
  obtain ⟨i0235, e0235⟩ := tet_label h S hf e235 e035 e025 e023
  obtain ⟨i1235, e1235⟩ := tet_label h S hf e235 e135 e125 e123
  rw [show interiorFaces ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ =
      [{0, 1, 2, 3, 5}].foldr insert ∅ by decide +kernel,
    show interiorFaces ({0, 1, 2, 3, 5} : Finset (Fin 6))ᶜ {0, 1, 2, 3, 5} =
      [{4}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {4, 5}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5},
      {1, 2, 4}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 4, 5}, {3, 4, 5}, {0, 1, 2, 4},
      {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 4},
      {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 3, 4, 5},
      {0, 1, 2, 4, 5}, {0, 1, 2, 3, 4}].foldr insert ∅ by decide +kernel]
  simp only [List.foldr]
  have hs {e : Finset (Fin 6)} {A : B} (hA : A ∈ R.obj e) : IsSimple A :=
    ρ.isSimple_of_mem (R.obj_subset e hA)
  have ht {A X Y : B} (g : ρ.hom A X Y) : Simple g.1 := ρ.simple_of_mem g.2
  refine Eq.trans ?_ (Eq.trans (hI
    (hs m01) (hs m02) (hs m03) (hs m05) (hs m12) (hs m13) (hs m15) (hs m23) (hs m25) (hs m35)
    g012.1 (ht g012) g013.1 (ht g013) g015.1 (ht g015) g023.1 (ht g023) g025.1 (ht g025)
    g035.1 (ht g035) g123.1 (ht g123) g125.1 (ht g125) g135.1 (ht g135) g235.1 (ht g235)
    (homBasis h _ _ i0123) (homDual h S _ _ i0125) (homBasis h _ _ i0135) (homDual h S _ _ i0235)
    (homBasis h _ _ i1235)
    (hR.objFamily (e := {0, 4}) rfl)
    (hR.objFamily (e := {1, 4}) rfl)
    (hR.objFamily (e := {2, 4}) rfl)
    (hR.objFamily (e := {3, 4}) rfl)
    (hR.objFamily (e := {4, 5}) rfl)
    (fun i04 i14 => triFamily hR 0 1 4 m01 (hR.objFamily_mem _ i14) (hR.objFamily_mem _ i04))
    (fun i04 i24 => triFamily hR 0 2 4 m02 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i04))
    (fun i04 i34 => triFamily hR 0 3 4 m03 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i04))
    (fun i04 i45 => triFamily hR 0 4 5 (hR.objFamily_mem _ i04) (hR.objFamily_mem _ i45) m05)
    (fun i14 i24 => triFamily hR 1 2 4 m12 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i14))
    (fun i14 i34 => triFamily hR 1 3 4 m13 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i14))
    (fun i14 i45 => triFamily hR 1 4 5 (hR.objFamily_mem _ i14) (hR.objFamily_mem _ i45) m15)
    (fun i24 i34 => triFamily hR 2 3 4 m23 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i24))
    (fun i24 i45 => triFamily hR 2 4 5 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i45) m25)
    (fun i34 i45 => triFamily hR 3 4 5 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i45) m35)) ?_)
  · simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one]
    simp (disch := decide) only [decide_eq_true, e0123, e0125, e0135, e0235, e1235]
    simp only [pentWeight_pos]
  · symm
    rw [complexSum_insert_vertex h S 4 (by decide)]
    refine congrArg (HMul.hMul _) ?_
    refine edge_sum h S hR 0 4 fun i04 => ?_
    refine edge_sum h S hR 1 4 fun i14 => ?_
    refine edge_sum h S hR 2 4 fun i24 => ?_
    refine edge_sum h S hR 3 4 fun i34 => ?_
    refine edge_sum h S hR 4 5 fun i45 => ?_
    refine tri_sum h S hR 0 1 4 m01 (hR.objFamily_mem _ i14) (hR.objFamily_mem _ i04) fun j014 =>
      ?_
    refine tri_sum h S hR 0 2 4 m02 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i04) fun j024 =>
      ?_
    refine tri_sum h S hR 0 3 4 m03 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i04) fun j034 =>
      ?_
    refine tri_sum h S hR 0 4 5 (hR.objFamily_mem _ i04) (hR.objFamily_mem _ i45) m05 fun j045 =>
      ?_
    refine tri_sum h S hR 1 2 4 m12 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i14) fun j124 =>
      ?_
    refine tri_sum h S hR 1 3 4 m13 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i14) fun j134 =>
      ?_
    refine tri_sum h S hR 1 4 5 (hR.objFamily_mem _ i14) (hR.objFamily_mem _ i45) m15 fun j145 =>
      ?_
    refine tri_sum h S hR 2 3 4 m23 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i24) fun j234 =>
      ?_
    refine tri_sum h S hR 2 4 5 (hR.objFamily_mem _ i24) (hR.objFamily_mem _ i45) m25 fun j245 =>
      ?_
    refine tri_sum h S hR 3 4 5 (hR.objFamily_mem _ i34) (hR.objFamily_mem _ i45) m35 fun j345 =>
      ?_
    refine tet_sum h S 0 1 2 4 (hR.homLabel _ _ _ _ _ j124) (hR.homLabel _ _ _ _ _ j024)
      (hR.homLabel _ _ _ _ _ j014) g012 fun i0124 => ?_
    refine tet_sum h S 0 1 3 4 (hR.homLabel _ _ _ _ _ j134) (hR.homLabel _ _ _ _ _ j034)
      (hR.homLabel _ _ _ _ _ j014) g013 fun i0134 => ?_
    refine tet_sum h S 0 1 4 5 (hR.homLabel _ _ _ _ _ j145) (hR.homLabel _ _ _ _ _ j045) g015
      (hR.homLabel _ _ _ _ _ j014) fun i0145 => ?_
    refine tet_sum h S 0 2 3 4 (hR.homLabel _ _ _ _ _ j234) (hR.homLabel _ _ _ _ _ j034)
      (hR.homLabel _ _ _ _ _ j024) g023 fun i0234 => ?_
    refine tet_sum h S 0 2 4 5 (hR.homLabel _ _ _ _ _ j245) (hR.homLabel _ _ _ _ _ j045) g025
      (hR.homLabel _ _ _ _ _ j024) fun i0245 => ?_
    refine tet_sum h S 0 3 4 5 (hR.homLabel _ _ _ _ _ j345) (hR.homLabel _ _ _ _ _ j045) g035
      (hR.homLabel _ _ _ _ _ j034) fun i0345 => ?_
    refine tet_sum h S 1 2 3 4 (hR.homLabel _ _ _ _ _ j234) (hR.homLabel _ _ _ _ _ j134)
      (hR.homLabel _ _ _ _ _ j124) g123 fun i1234 => ?_
    refine tet_sum h S 1 2 4 5 (hR.homLabel _ _ _ _ _ j245) (hR.homLabel _ _ _ _ _ j145) g125
      (hR.homLabel _ _ _ _ _ j124) fun i1245 => ?_
    refine tet_sum h S 1 3 4 5 (hR.homLabel _ _ _ _ _ j345) (hR.homLabel _ _ _ _ _ j145) g135
      (hR.homLabel _ _ _ _ _ j134) fun i1345 => ?_
    refine tet_sum h S 2 3 4 5 (hR.homLabel _ _ _ _ _ j345) (hR.homLabel _ _ _ _ _ j245) g235
      (hR.homLabel _ _ _ _ _ j234) fun i2345 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one, ← mul_assoc]
    simp (disch := decide) only [Function.update_self, Function.update_of_ne, decide_eq_true,
      decide_eq_false, e0123, e0125, e0135, e0235, e1235]
    simp only [pentWeight_pos, pentWeight_neg]
    rfl

end DouglasReutter.Locality
