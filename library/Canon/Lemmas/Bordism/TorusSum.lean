/-
Connected sums of closed oriented surfaces in the bordism category.
-/
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.GenusZero
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.TypeGenus

/-!
# Connected sums of closed surfaces as composites of bordisms

A closed oriented surface is a bordism from the empty one-manifold to itself.  Removing an open
disc from a closed surface `A` writes its class as `a ≫ [cap]`, with `a` a class from the empty
manifold to the circle, or as `[disc] ≫ b`; the connected sum of two closed surfaces is then the
composite `a ≫ b`.  This file computes with such composites: the pieces of a connected surface
are connected, the genus is additive, and the sphere and the torus have genus zero and one.

## Main results

* `BordismB.genus_sphere`, `BordismB.genus_torusBordism`: the genus of the sphere is zero and the
  genus of the torus is one.
* `BordismB.mk_eq_closedSurface_iff`: a closed surface has the class of the sphere with `γ`
  handles exactly when it is connected of genus `γ`.
* `BordismB.Hom.compCount_of_comp_mk_cap`, `BordismB.Hom.compCount_of_mk_disc_comp`: a surface
  with one boundary circle that becomes connected when the circle is closed by a disc is
  connected.
* `BordismB.Hom.comp_eq_closedSurface_add`: the connected sum of connected closed surfaces of
  genus `g` and `h` is the connected closed surface of genus `g + h`.
* `BordismB.mk_eq_closedSurface_add_of_isGluing`: the same for bordisms and their gluings.
* `BordismB.isOfType_carrier_of_mk_eq_closedSurface`: a closed surface with the class of the
  sphere with `g` handles is homeomorphic to the standard closed surface of genus `g`.
* `BordismB.exists_isGluing_disc`, `BordismB.exists_isGluing_connectedSum`: a connected closed
  surface is the disc closed by a surface with one boundary circle, and two connected closed
  surfaces have a connected sum, which is connected.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold CircleWitness

/-! ### The sphere and the torus -/

/-- The sphere `S²` is connected. -/
instance connectedSpace_sphere_one : ConnectedSpace (sphere 1).carrier := by
  have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1 + 1))) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one
  exact isConnected_iff_connectedSpace.1 h

/-- The genus of the sphere `S²` is zero. -/
theorem genus_sphere (c : ConnectedComponents (sphere 1).carrier) : genus (sphere 1) c = 0 := by
  have h := isOfType_carrier_of_connectedSpace (sphere 1) c
  have h' : Surface.IsOfType (sphere 1).carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  exact h.genus_unique h'

/-- The genus of the torus `S¹ × S¹` is one. -/
theorem genus_torusBordism (c : ConnectedComponents torusBordism.carrier) :
    genus torusBordism c = 1 :=
  (isOfType_carrier_of_connectedSpace torusBordism c).genus_unique
    Surface.isOfType_torusOverHalfSpace

/-! ### Connected closed surfaces -/

/-- A bordism whose class is connected is connected. -/
theorem connectedSpace_of_compCount_mk {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    (h : Hom.compCount (Hom.mk W : M ⟶ N) = 1) : ConnectedSpace W.carrier :=
  connectedSpace_of_card_connectedComponents_eq_one W ((Hom.compCount_mk W).symm.trans h)

/-- The genus of a connected bordism is the sum of the genera of its class. -/
theorem genus_eq_genusSum {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    [ConnectedSpace W.carrier] (c : ConnectedComponents W.carrier) :
    genus W c = Hom.genusSum (Hom.mk W : M ⟶ N) := by
  rw [Hom.genusSum_mk]
  exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm

/-- **Closed surfaces by genus.**  A closed oriented surface has the class of the sphere with
`γ` handles exactly when it is connected and of genus `γ`. -/
theorem mk_eq_closedSurface_iff
    (W : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) (γ : ℕ) :
    (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
        closedSurface γ ↔
      ConnectedSpace W.carrier ∧ ∀ c, genus W c = γ := by
  constructor
  · intro h
    have hc : ConnectedSpace W.carrier :=
      connectedSpace_of_compCount_mk W (by rw [h]; exact compCount_closedSurface γ)
    exact ⟨hc, fun c => by rw [genus_eq_genusSum, h, genusSum_closedSurface]⟩
  · rintro ⟨hc, hg⟩
    obtain ⟨W', hW'⟩ := Hom.exists_rep (closedSurface γ)
    have hc' : ConnectedSpace W'.carrier :=
      connectedSpace_of_compCount_mk W' (by rw [hW']; exact compCount_closedSurface γ)
    have hg' : ∀ c, genus W' c = γ := fun c => by
      rw [genus_eq_genusSum, hW', genusSum_closedSurface]
    rw [← hW']
    exact Hom.mk_eq_mk_iff.2 (equiv_of_genus_eq W W' fun c c' => by rw [hg c, hg' c'])

/-- The sphere `S²` is the closed surface without handles. -/
theorem mk_sphere :
    (Hom.mk (sphere 1) : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface 0 :=
  (mk_eq_closedSurface_iff _ 0).2 ⟨inferInstance, genus_sphere⟩

/-- The torus `S¹ × S¹` is the closed surface with one handle. -/
theorem mk_torusBordism :
    (Hom.mk torusBordism : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface 1 :=
  (mk_eq_closedSurface_iff _ 1).2 ⟨inferInstance, genus_torusBordism⟩

/-! ### Removing a disc -/

/-- The circle has a point. -/
instance nonempty_circle_carrier : Nonempty circle.carrier :=
  ⟨(1 : Circle)⟩

/-- The circle is connected. -/
instance connectedSpace_circle_carrier : ConnectedSpace circle.carrier :=
  inferInstanceAs (ConnectedSpace Circle)

/-- A map between two types with exactly one element each is bijective. -/
theorem bijective_of_subsingleton_of_nonempty {α β : Type*} [Subsingleton α] [Nonempty α]
    [Subsingleton β] (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

/-- A surface with one outgoing boundary circle which becomes connected when the circle is
closed by a disc is connected. -/
theorem Hom.compCount_of_comp_mk_cap {a : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle}
    (h : Hom.compCount (a ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) = 1) :
    Hom.compCount a = 1 := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep a
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W cap
  have hcomp : ((Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp, Hom.compCount_mk] at h
  have hsub : Subsingleton (ConnectedComponents X.carrier) :=
    (Fintype.card_le_one_iff_subsingleton).1 h.le
  have := connectedSpace_cap
  have hin : Function.Bijective cap.compIn := bijective_of_subsingleton_of_nonempty _
  rw [Hom.compCount_mk]
  refine Fintype.card_eq_one_iff.2
    ⟨ConnectedComponents.mk (W.outCollar (Manifold.halfLineMk 0, (1 : Circle))), fun v => ?_⟩
  exact hX.compMap_inl_injective hin _ _ (Subsingleton.elim _ _)

/-- A surface with one incoming boundary circle which becomes connected when the circle is
closed by a disc is connected. -/
theorem Hom.compCount_of_mk_disc_comp {b : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)}
    (h : Hom.compCount ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ b) = 1) :
    Hom.compCount b = 1 := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep b
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing disc W
  have hcomp : ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk W : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp, Hom.compCount_mk] at h
  have hsub : Subsingleton (ConnectedComponents X.carrier) :=
    (Fintype.card_le_one_iff_subsingleton).1 h.le
  have := connectedSpace_disc
  have hout : Function.Bijective disc.compOut := bijective_of_subsingleton_of_nonempty _
  rw [Hom.compCount_mk]
  refine Fintype.card_eq_one_iff.2
    ⟨ConnectedComponents.mk (W.inCollar (Manifold.halfLineMk 0, (1 : Circle))), fun v => ?_⟩
  exact hX.compMap_inr_injective hout _ _ (Subsingleton.elim _ _)

/-- Closing the boundary circle of a surface by a disc does not change the genus. -/
theorem Hom.genusSum_of_comp_mk_cap {a : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle} {g : ℕ}
    (h : a ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = closedSurface g) :
    Hom.genusSum a = g := by
  have hc : Hom.compCount a = 1 :=
    Hom.compCount_of_comp_mk_cap (by rw [h]; exact compCount_closedSurface g)
  have key := Hom.genusSum_comp a (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))
  rw [h, genusSum_closedSurface, compCount_closedSurface, hc, compCount_mk_cap, genusSum_mk_cap,
    card_circles_circle] at key
  omega

/-- Closing the boundary circle of a surface by a disc does not change the genus. -/
theorem Hom.genusSum_of_mk_disc_comp {b : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)} {g : ℕ}
    (h : (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ b = closedSurface g) :
    Hom.genusSum b = g := by
  have hc : Hom.compCount b = 1 :=
    Hom.compCount_of_mk_disc_comp (by rw [h]; exact compCount_closedSurface g)
  have key := Hom.genusSum_comp (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) b
  rw [h, genusSum_closedSurface, compCount_closedSurface, hc, compCount_mk_disc, genusSum_mk_disc,
    card_circles_circle] at key
  omega

/-! ### Connected sums -/

/-- **The genus of a connected sum.**  If `a` closed by a disc is the closed surface with `g`
handles and `b` closed by a disc is the closed surface with `h` handles, the composite of `a`
and `b`, their connected sum, is the closed surface with `g + h` handles. -/
theorem Hom.comp_eq_closedSurface_add {a : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle}
    {b : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)} {g h : ℕ}
    (ha : a ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = closedSurface g)
    (hb : (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ b = closedSurface h) :
    a ≫ b = closedSurface (g + h) := by
  have hca : Hom.compCount a = 1 :=
    Hom.compCount_of_comp_mk_cap (by rw [ha]; exact compCount_closedSurface g)
  have hcb : Hom.compCount b = 1 :=
    Hom.compCount_of_mk_disc_comp (by rw [hb]; exact compCount_closedSurface h)
  have hga := Hom.genusSum_of_comp_mk_cap ha
  have hgb := Hom.genusSum_of_mk_disc_comp hb
  have hsurj : Hom.IsInSurjective b := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep b
    have := connectedSpace_of_compCount_mk W hcb
    exact Hom.isInSurjective_mk_iff.2 (surjective_compIn_of_connectedSpace W)
  have hc : Hom.compCount (a ≫ b) = 1 := Hom.compCount_comp_eq_one hca hsurj
  have key := Hom.genusSum_comp a b
  rw [hca, hcb, hga, hgb, hc, card_circles_circle] at key
  obtain ⟨X, hX⟩ := Hom.exists_rep (a ≫ b)
  have hconn : ConnectedSpace X.carrier := connectedSpace_of_compCount_mk X (by rw [hX]; exact hc)
  rw [← hX]
  refine (mk_eq_closedSurface_iff X (g + h)).2 ⟨hconn, fun c => ?_⟩
  rw [genus_eq_genusSum, hX]
  omega

/-- The iterates of the handle add up. -/
theorem handlePow_add (h h' : ℕ) : handlePow (h + h') = handlePow h ≫ handlePow h' := by
  induction h' with
  | zero => rw [Nat.add_zero, handlePow_zero, Category.comp_id]
  | succ h' ih => rw [← Nat.add_assoc, handlePow_succ, ih, handlePow_succ, Category.assoc]

/-- The closed surface with `g + h` handles is a connected sum of the closed surfaces with `g`
and with `h` handles. -/
theorem closedSurface_add (g h : ℕ) :
    closedSurface (g + h) =
      ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow g) ≫
        (handlePow h ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) := by
  rw [closedSurface, handlePow_add, Category.assoc, Category.assoc, Category.assoc]

/-- The closed surface with `h` handles is the disc followed by `h` handles closed by a disc. -/
theorem closedSurface_eq_mk_disc_comp (h : ℕ) :
    closedSurface h = (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (handlePow h ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) := by
  rw [closedSurface, Category.assoc]

/-- **The genus of a connected sum of surfaces.**  Let `A` be a gluing of a surface `A'` with
one boundary circle and the reversed disc, `B` a gluing of the disc and a surface `B'` with one
boundary circle, and `M` a gluing of `A'` and `B'`.  If `A` and `B` are the closed surfaces with
`g` and with `h` handles, then `M` is the closed surface with `g + h` handles. -/
theorem mk_eq_closedSurface_add_of_isGluing
    {A B M : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    {A' : BordismB (ClosedOrientedManifold.empty 1) circle}
    {B' : BordismB circle (ClosedOrientedManifold.empty 1)}
    {i₁ : A'.carrier → A.carrier} {i₂ : cap.carrier → A.carrier}
    {k₁ : disc.carrier → B.carrier} {k₂ : B'.carrier → B.carrier}
    {j₁ : A'.carrier → M.carrier} {j₂ : B'.carrier → M.carrier}
    (h₁ : IsGluing A' cap A i₁ i₂) (h₂ : IsGluing disc B' B k₁ k₂) (h₃ : IsGluing A' B' M j₁ j₂)
    {g h : ℕ}
    (hA : (Hom.mk A : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface g)
    (hB : (Hom.mk B : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface h) :
    (Hom.mk M : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface (g + h) := by
  have e₁ : ((Hom.mk A' : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk A :=
    Hom.mk_comp_mk_eq_of_isGluing h₁
  have e₂ : ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk B' : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk B :=
    Hom.mk_comp_mk_eq_of_isGluing h₂
  have e₃ : ((Hom.mk A' : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk B' : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk M :=
    Hom.mk_comp_mk_eq_of_isGluing h₃
  rw [← e₃]
  exact Hom.comp_eq_closedSurface_add (e₁.trans hA) (e₂.trans hB)

/-- A closed surface with the class of the sphere with `g` handles is a closed orientable
surface of genus `g`: it is homeomorphic to the standard closed surface of genus `g`. -/
theorem isOfType_carrier_of_mk_eq_closedSurface
    {M : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)} {g : ℕ}
    (h : (Hom.mk M : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface g) : Surface.IsOfType M.carrier g 0 0 := by
  obtain ⟨hc, hg⟩ := (mk_eq_closedSurface_iff M g).1 h
  obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
  have h1 := isOfType_carrier_of_connectedSpace M (ConnectedComponents.mk x)
  have h0 : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  rwa [hg, h0] at h1

/-- **A closed surface is a disc closed by a surface with one boundary circle.**  A connected
closed oriented surface `T` is a gluing, along the circle, of the disc and of a connected surface
`W` from the circle to the empty manifold. -/
theorem exists_isGluing_disc
    (T : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace T.carrier] :
    ∃ (W : BordismB circle (ClosedOrientedManifold.empty 1)) (k₁ : disc.carrier → T.carrier)
      (k₂ : W.carrier → T.carrier), ConnectedSpace W.carrier ∧ IsGluing disc W T k₁ k₂ := by
  obtain ⟨x⟩ : Nonempty T.carrier := inferInstance
  have hT : (Hom.mk T : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      closedSurface (genus T (ConnectedComponents.mk x)) :=
    (mk_eq_closedSurface_iff T _).2
      ⟨inferInstance, fun c => by rw [Subsingleton.elim c (ConnectedComponents.mk x)]⟩
  obtain ⟨W, hW⟩ := Hom.exists_rep (handlePow (genus T (ConnectedComponents.mk x)) ≫
    (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)))
  have h1 : ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk W : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk T := by
    rw [hW, hT, closedSurface_eq_mk_disc_comp]
  obtain ⟨k₁, k₂, h⟩ := Hom.mk_comp_mk_eq_mk_iff.1 h1
  have hWc : Hom.compCount (Hom.mk W : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = 1 :=
    Hom.compCount_of_mk_disc_comp (by rw [h1, hT]; exact compCount_closedSurface _)
  exact ⟨W, k₁, k₂, connectedSpace_of_compCount_mk W hWc, h⟩

/-- **Existence of connected sums.**  Two connected closed oriented surfaces `A` and `B` have a
connected sum: `A` is a gluing of a surface `A'` with one boundary circle and the reversed disc,
`B` is a gluing of the disc and a surface `B'` with one boundary circle, and a gluing `M` of
`A'` and `B'` along the circle is a connected closed surface. -/
theorem exists_isGluing_connectedSum
    (A B : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] :
    ∃ (A' : BordismB (ClosedOrientedManifold.empty 1) circle)
      (B' : BordismB circle (ClosedOrientedManifold.empty 1))
      (i₁ : A'.carrier → A.carrier) (i₂ : cap.carrier → A.carrier)
      (k₁ : disc.carrier → B.carrier) (k₂ : B'.carrier → B.carrier)
      (M : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (j₁ : A'.carrier → M.carrier) (j₂ : B'.carrier → M.carrier),
      IsGluing A' cap A i₁ i₂ ∧ IsGluing disc B' B k₁ k₂ ∧ IsGluing A' B' M j₁ j₂ ∧
        ConnectedSpace M.carrier := by
  obtain ⟨A', i₁, i₂, hA'c, -, hA⟩ := exists_isGluing_cap A
  obtain ⟨B', k₁, k₂, hB'c, hB⟩ := exists_isGluing_disc B
  obtain ⟨M, j₁, j₂, hM⟩ := exists_isGluing A' B'
  refine ⟨A', B', i₁, i₂, k₁, k₂, M, j₁, j₂, hA, hB, hM, ?_⟩
  exact connectedSpace_of_card_connectedComponents_eq_one M
    (hM.card_connectedComponents_eq_one (card_connectedComponents_eq_one A')
      (surjective_compIn_of_connectedSpace B'))

end BordismB
