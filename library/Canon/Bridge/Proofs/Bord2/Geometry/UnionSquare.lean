/-
Disjoint unions of 2-bordisms as disjoint unions of bordisms with corners.
-/
import Canon.Bordism.TwoSum
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bridge.Proofs.Bord2.Geometry.Union

/-!
# Squares of disjoint unions

The square of a disjoint union of 2-bordisms is the disjoint union of the two squares; the
diffeomorphism carries the four collars of the disjoint union of the squares to those of the
square of the union, read through the diffeomorphisms of `Canon.Bridge.Proofs.Bord2.Geometry.Union`.

## Main definitions

* `Bridge.Bord2.sideUnion X X'`: the diffeomorphism of the sides.
* `Bridge.Bord2.squareUnion S T`: the diffeomorphism of the squares.

## Main results

* `Bridge.Bord2.preserves_squareUnion`, `Bridge.Bord2.squareUnion_collars`,
  `Bridge.Bord2.orientedSquareUnion_collars`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε} {M N : MooreBordism X Y}
  {M' N' : MooreBordism X' Y'}

/-- The cylinder over two sets of points side by side as the cylinder over their tagged union. -/
def sideUnion (X X' : BordismPoints ε) :
    (Unoriented.BordismB.cylinder ((pointManifold X).sum (pointManifold X'))).carrier
      ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
      (Unoriented.BordismB.cylinder (pointManifold (X.disjUnion X'))).carrier :=
  (Unoriented.BordismB.cylinderDiffeomorph _).trans
    (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr (pointsUnion X X')).trans
      (Unoriented.BordismB.cylinderDiffeomorph _).symm)

/-- The place of a point of the side over a tagged union. -/
theorem sideVal_sideUnion (u : Icc (0 : ℝ) 1)
    (x : ((pointManifold X).sum (pointManifold X')).carrier) :
    sideVal (X.disjUnion X') (sideUnion X X'
        ((Unoriented.BordismB.cylinderDiffeomorph _).symm (u, x))) =
      ((u : ℝ), (X.disjUnion X').toSubmanifold.incl (pointsUnion X X' x)) := by
  simp [sideVal, sideUnion]

/-- The place of a point of a side. -/
theorem sideVal_symm (u : Icc (0 : ℝ) 1) (x : X.toSubmanifold.Space) :
    sideVal X ((Unoriented.BordismB.cylinderDiffeomorph (pointManifold X)).symm (u, x)) =
      ((u : ℝ), X.toSubmanifold.incl x) := by
  simp [sideVal]

variable (S : Canon.TwoBordism M N) (T : Canon.TwoBordism M' N')

/-- The square of a disjoint union is the union of the tagged squares. -/
theorem squareSet_disjUnion :
    squareSet (S.disjUnion T) = pointTags.prodId.prodId.left.toFun '' squareSet S ∪
      pointTags.prodId.prodId.right.toFun '' squareSet T := by
  rw [squareSet, normaliseSurface_disjUnion]
  exact (union_inter_distrib_right _ _ _).trans
    (congrArg₂ (· ∪ ·) ((image_inter_preimage _ _ _).symm.trans rfl)
      ((image_inter_preimage _ _ _).symm.trans rfl))

/-- The square of a disjoint union is the disjoint union of the squares. -/
theorem exists_squareUnion :
    ∃ e : (Square S ⊕ Square T) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        Square (S.disjUnion T),
      ∀ p : Square S ⊕ Square T, squareVal (e p) =
        Sum.elim (pointTags.prodId.prodId.left.toFun ∘ squareVal (S := S))
          (pointTags.prodId.prodId.right.toFun ∘ squareVal (S := T)) p :=
  exists_diffeomorph_of_range_eq
    (isSmoothDomain_tagged pointTags.prodId.prodId (isSmoothDomain_squareVal (S := S))
      (isSmoothDomain_squareVal (S := T)))
    (isSmoothDomain_squareVal (S := S.disjUnion T))
    ((range_tagged pointTags.prodId.prodId (squareVal (S := S)) (squareVal (S := T))).trans (by
      rw [show range (squareVal (S := S.disjUnion T)) = squareSet (S.disjUnion T) from
          Subtype.range_coe, squareSet_disjUnion,
        show range (squareVal (S := S)) = squareSet S from Subtype.range_coe,
        show range (squareVal (S := T)) = squareSet T from Subtype.range_coe]))

/-- The diffeomorphism of the disjoint union of two squares with the square of the disjoint
union. -/
def squareUnion : (Square S ⊕ Square T) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
    Square (S.disjUnion T) :=
  (exists_squareUnion S T).choose

/-- The diffeomorphism on squares attaches the first tag. -/
theorem squareVal_squareUnion_inl (z : Square S) :
    squareVal (squareUnion S T (Sum.inl z)) = pointTags.prodId.prodId.left.toFun (squareVal z) :=
  (exists_squareUnion S T).choose_spec (Sum.inl z)

/-- The diffeomorphism on squares attaches the second tag. -/
theorem squareVal_squareUnion_inr (z : Square T) :
    squareVal (squareUnion S T (Sum.inr z)) = pointTags.prodId.prodId.right.toFun (squareVal z) :=
  (exists_squareUnion S T).choose_spec (Sum.inr z)

/-- Near the boundary the profiles of a union and of its summands agree. -/
theorem exists_squareProfile_disjUnion_eq : ∃ η > (0 : ℝ), ∀ r : EuclideanHalfSpace 1, r.1 0 < η →
    squareProfile (S.disjUnion T) (halfLineCoord r) = squareProfile S (halfLineCoord r) ∧
    squareProfile (S.disjUnion T) (halfLineCoord r) = squareProfile T (halfLineCoord r) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_square T).exists_eq
  obtain ⟨η, hη, h⟩ := (isCollarProfile_square (S.disjUnion T)).exists_eq
  refine ⟨min η (min η₁ η₂), lt_min hη (lt_min hη₁ hη₂), fun r hr => ?_⟩
  have h0 := halfLineCoord_nonneg r
  have he := h _ h0 (hr.trans_le (min_le_left _ _))
  exact ⟨he.trans (h₁ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).symm,
    he.trans (h₂ _ h0 (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).symm⟩

/-- Near the edges the diffeomorphism of squares carries the collars of the disjoint union of
squares to those of the square of the disjoint union. -/
theorem squareUnion_collars : ∃ η > (0 : ℝ),
    (∀ (r : EuclideanHalfSpace 1) (z : Slab M ⊕ Slab M'), r.1 0 < η →
      squareUnion S T (((square S).sum (square T)).sourceCollar (r, z)) =
        squareSourceCollar (S.disjUnion T) (r, slabUnion M M' z)) ∧
    (∀ (r : EuclideanHalfSpace 1) (z : Slab N ⊕ Slab N'), r.1 0 < η →
      squareUnion S T (((square S).sum (square T)).targetCollar (r, z)) =
        squareTargetCollar (S.disjUnion T) (r, slabUnion N N' z)) ∧
    (∀ (r : EuclideanHalfSpace 1)
        (q : (Unoriented.BordismB.cylinder ((pointManifold X).sum (pointManifold X'))).carrier),
      r.1 0 < η → squareUnion S T (((square S).sum (square T)).inCollar (r, q)) =
        squareInCollar (S.disjUnion T) (r, sideUnion X X' q)) ∧
    ∀ (r : EuclideanHalfSpace 1)
        (q : (Unoriented.BordismB.cylinder ((pointManifold Y).sum (pointManifold Y'))).carrier),
      r.1 0 < η → squareUnion S T (((square S).sum (square T)).outCollar (r, q)) =
        squareOutCollar (S.disjUnion T) (r, sideUnion Y Y' q) := by
  obtain ⟨η, hη, h⟩ := exists_squareProfile_disjUnion_eq S T
  refine ⟨η, hη, ?_, ?_, ?_, ?_⟩
  · rintro r (z | z) hr
    · exact isSmoothDomain_squareVal.injective ((squareVal_squareUnion_inl S T _).trans
        (Prod.ext (h r hr).1.symm (slabVal_slabUnion_inl M M' z).symm))
    · exact isSmoothDomain_squareVal.injective ((squareVal_squareUnion_inr S T _).trans
        (Prod.ext (h r hr).2.symm (slabVal_slabUnion_inr M M' z).symm))
  · rintro r (z | z) hr
    · exact isSmoothDomain_squareVal.injective ((squareVal_squareUnion_inl S T _).trans
        (Prod.ext (congrArg (1 - ·) (h r hr).1.symm) (slabVal_slabUnion_inl N N' z).symm))
    · exact isSmoothDomain_squareVal.injective ((squareVal_squareUnion_inr S T _).trans
        (Prod.ext (congrArg (1 - ·) (h r hr).2.symm) (slabVal_slabUnion_inr N N' z).symm))
  · intro r q hr
    obtain ⟨⟨u, x⟩, rfl⟩ := (Unoriented.BordismB.cylinderDiffeomorph
      ((pointManifold X).sum (pointManifold X'))).symm.surjective q
    have hR : squareVal (squareInCollar (S.disjUnion T) (r, sideUnion X X'
        ((Unoriented.BordismB.cylinderDiffeomorph _).symm (u, x)))) =
          ((u : ℝ), (squareProfile (S.disjUnion T) (halfLineCoord r),
            (X.disjUnion X').toSubmanifold.incl (pointsUnion X X' x))) :=
      congrArg (fun w => swapLine BordismAmbient (_, w)) (sideVal_sideUnion u x)
    refine isSmoothDomain_squareVal.injective (Eq.trans ?_ hR.symm)
    rcases x with x | x
    · rw [incl_pointsUnion_inl, (h r hr).1]
      refine Eq.trans ?_ (congrArg (fun w => pointTags.prodId.prodId.left.toFun
        (swapLine BordismAmbient (squareProfile S (halfLineCoord r), w))) (sideVal_symm u x))
      refine (congrArg squareVal (congrArg (squareUnion S T) ?_)).trans
        (squareVal_squareUnion_inl S T (squareInCollar S (r,
          (Unoriented.BordismB.cylinderDiffeomorph (pointManifold X)).symm (u, x))))
      simp [Unoriented.BordismB.TwoBordism.sum, Unoriented.BordismB.cylinderSumDiffeomorph,
        Manifold.sumCollar]
      rfl
    · rw [incl_pointsUnion_inr, (h r hr).2]
      refine Eq.trans ?_ (congrArg (fun w => pointTags.prodId.prodId.right.toFun
        (swapLine BordismAmbient (squareProfile T (halfLineCoord r), w))) (sideVal_symm u x))
      refine (congrArg squareVal (congrArg (squareUnion S T) ?_)).trans
        (squareVal_squareUnion_inr S T (squareInCollar T (r,
          (Unoriented.BordismB.cylinderDiffeomorph (pointManifold X')).symm (u, x))))
      simp [Unoriented.BordismB.TwoBordism.sum, Unoriented.BordismB.cylinderSumDiffeomorph,
        Manifold.sumCollar]
      rfl
  · intro r q hr
    obtain ⟨⟨u, x⟩, rfl⟩ := (Unoriented.BordismB.cylinderDiffeomorph
      ((pointManifold Y).sum (pointManifold Y'))).symm.surjective q
    have hR : squareVal (squareOutCollar (S.disjUnion T) (r, sideUnion Y Y'
        ((Unoriented.BordismB.cylinderDiffeomorph _).symm (u, x)))) =
          ((u : ℝ), (1 - squareProfile (S.disjUnion T) (halfLineCoord r),
            (Y.disjUnion Y').toSubmanifold.incl (pointsUnion Y Y' x))) :=
      congrArg (fun w => swapLine BordismAmbient (reflectLine (ℝ × BordismAmbient) (_, w)))
        (sideVal_sideUnion u x)
    refine isSmoothDomain_squareVal.injective (Eq.trans ?_ hR.symm)
    rcases x with x | x
    · rw [incl_pointsUnion_inl, (h r hr).1]
      refine Eq.trans ?_ (congrArg (fun w => pointTags.prodId.prodId.left.toFun
        (swapLine BordismAmbient (reflectLine (ℝ × BordismAmbient)
          (squareProfile S (halfLineCoord r), w)))) (sideVal_symm u x))
      refine (congrArg squareVal (congrArg (squareUnion S T) ?_)).trans
        (squareVal_squareUnion_inl S T (squareOutCollar S (r,
          (Unoriented.BordismB.cylinderDiffeomorph (pointManifold Y)).symm (u, x))))
      simp [Unoriented.BordismB.TwoBordism.sum, Unoriented.BordismB.cylinderSumDiffeomorph,
        Manifold.sumCollar]
      rfl
    · rw [incl_pointsUnion_inr, (h r hr).2]
      refine Eq.trans ?_ (congrArg (fun w => pointTags.prodId.prodId.right.toFun
        (swapLine BordismAmbient (reflectLine (ℝ × BordismAmbient)
          (squareProfile T (halfLineCoord r), w)))) (sideVal_symm u x))
      refine (congrArg squareVal (congrArg (squareUnion S T) ?_)).trans
        (squareVal_squareUnion_inr S T (squareOutCollar T (r,
          (Unoriented.BordismB.cylinderDiffeomorph (pointManifold Y')).symm (u, x))))
      simp [Unoriented.BordismB.TwoBordism.sum, Unoriented.BordismB.cylinderSumDiffeomorph,
        Manifold.sumCollar]
      rfl

/-- For signs in `ℤˣ` the diffeomorphism of squares carries the collars of the disjoint union of
oriented squares to those of the square of the disjoint union. -/
theorem orientedSquareUnion_collars {X X' Y Y' : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    {M' N' : MooreBordism X' Y'} (S : Canon.TwoBordism M N) (T : Canon.TwoBordism M' N') :
    ∃ η > (0 : ℝ),
    (∀ (r : EuclideanHalfSpace 1) (z : Slab M ⊕ Slab M'), r.1 0 < η →
      squareUnion S T (((orientedSquare S).sum (orientedSquare T)).sourceCollar (r, z)) =
        squareSourceCollar (S.disjUnion T) (r, slabUnion M M' z)) ∧
    (∀ (r : EuclideanHalfSpace 1) (z : Slab N ⊕ Slab N'), r.1 0 < η →
      squareUnion S T (((orientedSquare S).sum (orientedSquare T)).targetCollar (r, z)) =
        squareTargetCollar (S.disjUnion T) (r, slabUnion N N' z)) ∧
    (∀ (r : EuclideanHalfSpace 1)
        (q : (BordismB.cylinder ((orientedPoints X).sum (orientedPoints X'))).carrier),
      r.1 0 < η → squareUnion S T (((orientedSquare S).sum (orientedSquare T)).inCollar (r, q)) =
        squareInCollar (S.disjUnion T) (r, sideUnion X X' q)) ∧
    ∀ (r : EuclideanHalfSpace 1)
        (q : (BordismB.cylinder ((orientedPoints Y).sum (orientedPoints Y'))).carrier),
      r.1 0 < η → squareUnion S T (((orientedSquare S).sum (orientedSquare T)).outCollar (r, q)) =
        squareOutCollar (S.disjUnion T) (r, sideUnion Y Y' q) :=
  squareUnion_collars S T

/-- The diffeomorphism on squares preserves orientations. -/
theorem preserves_squareUnion {X X' Y Y' : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    {M' N' : MooreBordism X' Y'} (S : Canon.TwoBordism M N) (T : Canon.TwoBordism M' N') :
    ((squareOrientation S).sum (squareOrientation T)).Preserves
      (squareOrientation (S.disjUnion T)) (squareUnion S T) := by
  have hl : IsSignedMap pointTags.prodId.prodId.left.toFun (normaliseSurface S).toSubmanifold
      (normaliseSurface (S.disjUnion T)).toSubmanifold := by
    rw [normaliseSurface_disjUnion]
    exact pointTags.prodId.prodId.isSignedMap_left _ _
  have hr : IsSignedMap pointTags.prodId.prodId.right.toFun (normaliseSurface T).toSubmanifold
      (normaliseSurface (S.disjUnion T)).toSubmanifold := by
    rw [normaliseSurface_disjUnion]
    exact pointTags.prodId.prodId.isSignedMap_right _ _
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact preserves_comap_domainMap contMDiff_squarePoint bijective_mfderiv_squarePoint
      contMDiff_squarePoint bijective_mfderiv_squarePoint
      ((squareUnion S T).contMDiff.comp ContMDiff.inl) hl
      fun z => squareVal_squareUnion_inl S T z
  · exact preserves_comap_domainMap contMDiff_squarePoint bijective_mfderiv_squarePoint
      contMDiff_squarePoint bijective_mfderiv_squarePoint
      ((squareUnion S T).contMDiff.comp ContMDiff.inr) hr
      fun z => squareVal_squareUnion_inr S T z

end Bridge.Bord2
