/-
2-bordisms between Moore bordisms as bordisms with corners.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bridge.Proofs.Bord2.Geometry.Slab
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# 2-bordisms as bordisms with corners

The part over the unit square of a normalised 2-bordism is a compact manifold with corners, the
*square*.  Near the horizontal edges it is the product of the interval with the slabs of the two
Moore bordisms, near the vertical edges the product of the square with the points of the source
and of the target; this gives the four collars of a bordism between bordisms.

## Main definitions

* `Bridge.Bord2.Square S`, `Bridge.Bord2.squareVal`, `Bridge.Bord2.squarePoint`: the square, its
  inclusion and its map into the normalised surface.
* `Bridge.Bord2.square S`: the square as a bordism between the slabs.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

/-- The exchange of height and time. -/
def swapLine (V : Type*) [TopologicalSpace V] : ℝ × (ℝ × V) ≃ₜ ℝ × (ℝ × V) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exchange of height and time is smooth. -/
theorem contDiff_swapLine (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (swapLine V) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

variable {ε : Type} [InvolutiveNeg ε]

/-- The inclusion of the cylinder over a set of points in the strip. -/
def sideVal (X : BordismPoints ε)
    (q : (Unoriented.BordismB.cylinder (pointManifold X)).carrier) : ℝ × BordismAmbient :=
  let p : Icc (0 : ℝ) 1 × X.toSubmanifold.Space :=
    Unoriented.BordismB.cylinderDiffeomorph (pointManifold X) q
  ((p.1 : ℝ), X.toSubmanifold.incl p.2)

/-- The product of the unit interval with a signed submanifold is a smooth domain. -/
theorem isSmoothDomain_Icc_prod {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (P : SignedSubmanifold ε d V) :
    IsSmoothDomain ((𝓡∂ 1).prod (𝓡 d))
      (fun p : Icc (0 : ℝ) 1 × P.Space => ((p.1 : ℝ), P.incl p.2)) where
  injective := fun p q h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (P.incl_injective (congrArg Prod.snd h))
  contMDiff := (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (P.contMDiff_incl.comp contMDiff_snd)
  lift := by
    intro E' _ _ H' _ J Q _ _ f x hf
    have h := (contMDiffAt_prod_module_iff _).1 hf
    exact ContMDiffAt.prodMk ((isRealCoord_Icc (a := (0 : ℝ)) (b := 1)).contMDiffAt_of_coord
      J _ x (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1.continuousAt) h.1)
      (P.contMDiffAt_of_incl h.2)

/-- The inclusion of the cylinder over a set of points is a smooth domain. -/
theorem isSmoothDomain_sideVal (X : BordismPoints ε) :
    IsSmoothDomain (𝓡∂ 1) (sideVal X) :=
  (isSmoothDomain_Icc_prod X.toSubmanifold).comp_diffeomorph
    (Unoriented.BordismB.cylinderDiffeomorph (pointManifold X))

/-- The cylinder over a set of points is the product of the interval with the points. -/
theorem range_sideVal (X : BordismPoints ε) :
    range (sideVal X) = Icc (0 : ℝ) 1 ×ˢ X.toSubmanifold.carrier := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Subtype.property _, X.toSubmanifold.incl_mem _⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨(Unoriented.BordismB.cylinderDiffeomorph (pointManifold X)).symm
      (⟨q.1, h₁⟩, X.toSubmanifold.point q.2 h₂), ?_⟩
    rw [sideVal, Diffeomorph.apply_symm_apply]
    rfl

/-- The collar of the incoming end of a cylinder in the strip. -/
theorem sideVal_inCollar (X : BordismPoints ε)
    (p : EuclideanHalfSpace 1 × X.toSubmanifold.Space) :
    sideVal X ((Unoriented.BordismB.cylinder (pointManifold X)).inCollar p) =
      (BordismB.collarProfile (halfLineCoord p.1), X.toSubmanifold.incl p.2) :=
  Prod.ext (BordismB.cylinderInCollar_fst p) rfl

/-- The collar of the outgoing end of a cylinder in the strip. -/
theorem sideVal_outCollar (X : BordismPoints ε)
    (p : EuclideanHalfSpace 1 × X.toSubmanifold.Space) :
    sideVal X ((Unoriented.BordismB.cylinder (pointManifold X)).outCollar p) =
      (1 - BordismB.collarProfile (halfLineCoord p.1), X.toSubmanifold.incl p.2) :=
  Prod.ext (BordismB.cylinderOutCollar_fst p) rfl

variable {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- The part of a normalised 2-bordism over the unit square. -/
def squareSet (S : Canon.TwoBordism M N) : Set SurfaceAmbient :=
  (normaliseSurface S).toSubmanifold.carrier ∩
    Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient))

/-- A normalised 2-bordism is cylindrical along the four edges of the square, on strips carried
by a collar profile. -/
theorem exists_squareProfile (S : Canon.TwoBordism M N) : ∃ c σ, 0 < c ∧ c ≤ 1 / 4 ∧
    SignedSubmanifold.AgreeOn {q | q.1 < c} (normaliseSurface S).toSubmanifold
      (normalise M).toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn {q | 1 - c < q.1} (normaliseSurface S).toSubmanifold
      (normalise N).toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn {q | q.2.1 < c} (normaliseSurface S).toSubmanifold X.sheet ∧
    SignedSubmanifold.AgreeOn {q | 1 - c < q.2.1} (normaliseSurface S).toSubmanifold Y.sheet ∧
    IsCollarProfile c σ := by
  obtain ⟨R, hR⟩ := exists_isBoxed S
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  obtain ⟨δ₀, hδ₀, hl⟩ := S.exists_left
  have hl' : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio (min δ₀ 1) ×ˢ univ)) S.toSubmanifold
      X.sheet :=
    hl.mono fun q hq => ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩
  obtain ⟨c, σ, hc, hcδ, hσ⟩ := exists_isCollarProfile
    (δ := min (1 / 4) (min (Real.sigmoid (-R))
      (min (1 - Real.sigmoid R) (Real.sigmoid (min δ₀ 1)))))
    (lt_min (by norm_num) (lt_min (Real.sigmoid_pos _)
      (lt_min (sub_pos.2 (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _))))
  simp only [le_min_iff] at hcδ
  refine ⟨c, σ, hc, hcδ.1, ?_, ?_, ?_, ?_, hσ⟩ <;> rw [normaliseSurface_eq hR hE le_rfl]
  · exact (hE.surface_bottom hR le_rfl).mono fun q hq =>
      (show q.1 < c from hq).trans_le hcδ.2.1
  · exact (hE.surface_top hR le_rfl).mono fun q hq => show Real.sigmoid R < q.1 by
      linarith [show 1 - c < q.1 from hq, hcδ.2.2.1]
  · exact (hE.surface_left (lt_min hδ₀ one_pos)
      ((min_le_right _ _).trans (by linarith [hR.one_le])) hl').mono fun q hq =>
        (show q.2.1 < c from hq).trans_le hcδ.2.2.2
  · exact (hE.surface_right hR le_rfl).mono fun q hq => show Real.sigmoid R < q.2.1 by
      linarith [show 1 - c < q.2.1 from hq, hcδ.2.2.1]

/-- The width of the collars of a square. -/
def squareWidth (S : Canon.TwoBordism M N) : ℝ :=
  (exists_squareProfile S).choose

/-- The profile of the collars of a square. -/
def squareProfile (S : Canon.TwoBordism M N) : ℝ → ℝ :=
  (exists_squareProfile S).choose_spec.choose

variable (S : Canon.TwoBordism M N)

/-- The collars of a square have positive width. -/
theorem squareWidth_pos : 0 < squareWidth S :=
  (exists_squareProfile S).choose_spec.choose_spec.1

/-- The collars of a square are at most a quarter wide. -/
theorem squareWidth_le : squareWidth S ≤ 1 / 4 :=
  (exists_squareProfile S).choose_spec.choose_spec.2.1

/-- Along the lower edge a normalised 2-bordism is the cylinder on the source. -/
theorem agreeOn_square_bottom :
    SignedSubmanifold.AgreeOn {q | q.1 < squareWidth S} (normaliseSurface S).toSubmanifold
      (normalise M).toSubmanifold.cylinder :=
  (exists_squareProfile S).choose_spec.choose_spec.2.2.1

/-- Along the upper edge a normalised 2-bordism is the cylinder on the target. -/
theorem agreeOn_square_top :
    SignedSubmanifold.AgreeOn {q | 1 - squareWidth S < q.1} (normaliseSurface S).toSubmanifold
      (normalise N).toSubmanifold.cylinder :=
  (exists_squareProfile S).choose_spec.choose_spec.2.2.2.1

/-- Along the edge of early times a normalised 2-bordism is the sheet of the source object. -/
theorem agreeOn_square_left :
    SignedSubmanifold.AgreeOn {q | q.2.1 < squareWidth S} (normaliseSurface S).toSubmanifold
      X.sheet :=
  (exists_squareProfile S).choose_spec.choose_spec.2.2.2.2.1

/-- Along the edge of late times a normalised 2-bordism is the sheet of the target object. -/
theorem agreeOn_square_right :
    SignedSubmanifold.AgreeOn {q | 1 - squareWidth S < q.2.1}
      (normaliseSurface S).toSubmanifold Y.sheet :=
  (exists_squareProfile S).choose_spec.choose_spec.2.2.2.2.2.1

/-- The profile of the collars of a square is one of their width. -/
theorem isCollarProfile_square : IsCollarProfile (squareWidth S) (squareProfile S) :=
  (exists_squareProfile S).choose_spec.choose_spec.2.2.2.2.2.2

/-- The points of a normalised 2-bordism along the lower edge. -/
theorem mem_surface_iff_bottom {q : SurfaceAmbient} (h : q.1 < squareWidth S) :
    q ∈ (normaliseSurface S).toSubmanifold.carrier ↔
      q.2 ∈ (normalise M).toSubmanifold.carrier :=
  (agreeOn_square_bottom S q h).1.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- The points of a normalised 2-bordism along the upper edge. -/
theorem mem_surface_iff_top {q : SurfaceAmbient} (h : 1 - squareWidth S < q.1) :
    q ∈ (normaliseSurface S).toSubmanifold.carrier ↔
      q.2 ∈ (normalise N).toSubmanifold.carrier :=
  (agreeOn_square_top S q h).1.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- The points of a normalised 2-bordism along the edge of early times. -/
theorem mem_surface_iff_left {q : SurfaceAmbient} (h : q.2.1 < squareWidth S) :
    q ∈ (normaliseSurface S).toSubmanifold.carrier ↔ q.2.2 ∈ X.toSubmanifold.carrier :=
  (agreeOn_square_left S q h).1.trans ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

/-- The points of a normalised 2-bordism along the edge of late times. -/
theorem mem_surface_iff_right {q : SurfaceAmbient} (h : 1 - squareWidth S < q.2.1) :
    q ∈ (normaliseSurface S).toSubmanifold.carrier ↔ q.2.2 ∈ Y.toSubmanifold.carrier :=
  (agreeOn_square_right S q h).1.trans ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

/-- The square of a 2-bordism has parametrisations by the quadrant. -/
theorem exists_squareChart (x : squareSet S) :
    ∃ c : DomainChart ((𝓡∂ 1).prod (𝓡∂ 1)) (squareSet S), (x : SurfaceAmbient) ∈ c.source :=
  DomainChart.exists_of_surface (normaliseSurface S).toSubmanifold.isSubmanifold
    (exists_slabChart M) (exists_slabChart N) X.toSubmanifold.isSubmanifold
    Y.toSubmanifold.isSubmanifold (squareWidth_pos S) (fun _ h => mem_surface_iff_bottom S h)
    (fun _ h => mem_surface_iff_top S h) (fun _ h => mem_surface_iff_left S h)
    (fun _ h => mem_surface_iff_right S h) x

/-- The square of a 2-bordism. -/
def Square : Type :=
  ↥(squareSet S)

instance : TopologicalSpace (Square S) := inferInstanceAs (TopologicalSpace ↥(squareSet S))

instance : T2Space (Square S) := inferInstanceAs (T2Space ↥(squareSet S))

instance : CompactSpace (Square S) := by
  refine (isCompact_iff_compactSpace (s := squareSet S)).1 ?_
  have h : squareSet S = (normaliseSurface S).toSubmanifold.carrier ∩
      heightTime ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext q
    simp [squareSet, heightTime, and_assoc, and_left_comm]
  rw [h]
  exact (normaliseSurface S).isCompact_inter _ (isCompact_Icc.prod isCompact_Icc)

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (Square S) :=
  DomainChart.chartedSpace (exists_squareChart S)

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (Square S) :=
  DomainChart.isManifold (exists_squareChart S)

variable {S}

/-- The place of a point of a square. -/
def squareVal (z : Square S) : SurfaceAmbient :=
  Subtype.val z

/-- The place of a point of a square lies on the normalised surface, over the unit square. -/
theorem squareVal_mem (z : Square S) : squareVal z ∈ squareSet S :=
  Subtype.property z

/-- The inclusion of a square is a smooth domain. -/
theorem isSmoothDomain_squareVal :
    IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := S)) :=
  DomainChart.isSmoothDomain (exists_squareChart S)

/-- A point of a square as a point of the normalised surface. -/
def squarePoint (z : Square S) : (normaliseSurface S).toSubmanifold.Space :=
  (normaliseSurface S).toSubmanifold.point (squareVal z) (squareVal_mem z).1

variable (S)

/-- The values of the collar profile of a square. -/
theorem squareProfile_mem (r : EuclideanHalfSpace 1) :
    squareProfile S (halfLineCoord r) ∈ Ico 0 (squareWidth S) ∧
      squareProfile S (halfLineCoord r) ∈ Icc (0 : ℝ) 1 := by
  have h := (isCollarProfile_square S).mem _ (halfLineCoord_nonneg r)
  exact ⟨h, h.1, by linarith [h.2, squareWidth_le S]⟩

/-- The collar `(r, z) ↦ (σ r, z)` of the source. -/
def squareSourceCollar (p : EuclideanHalfSpace 1 × Slab M) : Square S :=
  ⟨(squareProfile S (halfLineCoord p.1), slabVal p.2),
    (mem_surface_iff_bottom S (squareProfile_mem S p.1).1.2).2 (slabVal_mem p.2).1,
    (squareProfile_mem S p.1).2, (slabVal_mem p.2).2.1, trivial⟩

/-- The collar `(r, z) ↦ (1 - σ r, z)` of the target. -/
def squareTargetCollar (p : EuclideanHalfSpace 1 × Slab N) : Square S :=
  ⟨(1 - squareProfile S (halfLineCoord p.1), slabVal p.2),
    (mem_surface_iff_top S (show 1 - squareWidth S < 1 - squareProfile S _ by
      linarith [(squareProfile_mem S p.1).1.2])).2 (slabVal_mem p.2).1,
    ⟨by linarith [(squareProfile_mem S p.1).2.2], by linarith [(squareProfile_mem S p.1).2.1]⟩,
    (slabVal_mem p.2).2.1, trivial⟩

/-- The collar `(r, (u, x)) ↦ (u, σ r, x)` of the side over the source object. -/
def squareInCollar
    (p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder (pointManifold X)).carrier) :
    Square S :=
  ⟨swapLine BordismAmbient (squareProfile S (halfLineCoord p.1), sideVal X p.2),
    (mem_surface_iff_left S (squareProfile_mem S p.1).1.2).2
      ((range_sideVal X).le (mem_range_self p.2)).2,
    ((range_sideVal X).le (mem_range_self p.2)).1, (squareProfile_mem S p.1).2, trivial⟩

/-- The collar `(r, (u, y)) ↦ (u, 1 - σ r, y)` of the side over the target object. -/
def squareOutCollar
    (p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder (pointManifold Y)).carrier) :
    Square S :=
  ⟨swapLine BordismAmbient
      (reflectLine (ℝ × BordismAmbient) (squareProfile S (halfLineCoord p.1), sideVal Y p.2)),
    (mem_surface_iff_right S (show 1 - squareWidth S < 1 - squareProfile S _ by
      linarith [(squareProfile_mem S p.1).1.2])).2 ((range_sideVal Y).le (mem_range_self p.2)).2,
    ((range_sideVal Y).le (mem_range_self p.2)).1,
    ⟨show (0 : ℝ) ≤ 1 - squareProfile S (halfLineCoord p.1) by
      linarith [(squareProfile_mem S p.1).2.2], show 1 - squareProfile S (halfLineCoord p.1) ≤ 1 by
      linarith [(squareProfile_mem S p.1).2.1]⟩, trivial⟩

/-- Along the lower edge a square is a product. -/
theorem square_product_bottom (k : Square S)
    (hk : ((Homeomorph.refl SurfaceAmbient).symm (squareVal k)).1 < squareWidth S) :
    0 ≤ ((Homeomorph.refl SurfaceAmbient).symm (squareVal k)).1 ∧
      ((Homeomorph.refl SurfaceAmbient).symm (squareVal k)).2 ∈ range (slabVal (M := M)) :=
  ⟨(squareVal_mem k).2.1.1,
    ⟨⟨(squareVal k).2, (mem_surface_iff_bottom S hk).1 (squareVal_mem k).1,
      (squareVal_mem k).2.2.1, trivial⟩, rfl⟩⟩

/-- Along the upper edge a square is a product. -/
theorem square_product_top (k : Square S)
    (hk : ((reflectLine (ℝ × BordismAmbient)).symm (squareVal k)).1 < squareWidth S) :
    0 ≤ ((reflectLine (ℝ × BordismAmbient)).symm (squareVal k)).1 ∧
      ((reflectLine (ℝ × BordismAmbient)).symm (squareVal k)).2 ∈ range (slabVal (M := N)) := by
  have hk' : 1 - (squareVal k).1 < squareWidth S := hk
  exact ⟨sub_nonneg.2 (squareVal_mem k).2.1.2,
    ⟨⟨(squareVal k).2, (mem_surface_iff_top S (by linarith)).1 (squareVal_mem k).1,
      (squareVal_mem k).2.2.1, trivial⟩, rfl⟩⟩

/-- Along the edge of early times a square is a product. -/
theorem square_product_left (k : Square S)
    (hk : ((swapLine BordismAmbient).symm (squareVal k)).1 < squareWidth S) :
    0 ≤ ((swapLine BordismAmbient).symm (squareVal k)).1 ∧
      ((swapLine BordismAmbient).symm (squareVal k)).2 ∈ range (sideVal X) :=
  ⟨(squareVal_mem k).2.2.1.1, by
    rw [range_sideVal]
    exact ⟨(squareVal_mem k).2.1, (mem_surface_iff_left S hk).1 (squareVal_mem k).1⟩⟩

/-- Along the edge of late times a square is a product. -/
theorem square_product_right (k : Square S)
    (hk : (((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient)).symm
      (squareVal k)).1 < squareWidth S) :
    0 ≤ (((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient)).symm
        (squareVal k)).1 ∧
      (((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient)).symm
        (squareVal k)).2 ∈ range (sideVal Y) := by
  have hk' : 1 - (squareVal k).2.1 < squareWidth S := hk
  refine ⟨sub_nonneg.2 (squareVal_mem k).2.2.1.2, ?_⟩
  rw [range_sideVal]
  exact ⟨(squareVal_mem k).2.1, (mem_surface_iff_right S
    (show 1 - squareWidth S < (squareVal k).2.1 by linarith)).1 (squareVal_mem k).1⟩

/-- The collar of the source is an injective local diffeomorphism onto the lowest strip. -/
theorem squareSourceCollar_spec :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (squareSourceCollar S) ∧
      Function.Injective (squareSourceCollar S) ∧
      range (squareSourceCollar S) = {k | (squareVal k).1 < squareWidth S} :=
  isLocalDiffeomorph_collar isSmoothDomain_squareVal isSmoothDomain_slabVal (Homeomorph.refl _)
    contDiff_id contDiff_id (isCollarProfile_square S) (fun _ => rfl) (square_product_bottom S)

/-- The collar of the target is an injective local diffeomorphism onto the highest strip. -/
theorem squareTargetCollar_spec :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (squareTargetCollar S) ∧
      Function.Injective (squareTargetCollar S) ∧
      range (squareTargetCollar S) = {k | 1 - (squareVal k).1 < squareWidth S} :=
  isLocalDiffeomorph_collar isSmoothDomain_squareVal isSmoothDomain_slabVal
    (reflectLine (ℝ × BordismAmbient)) (contDiff_reflectLine _) (contDiff_reflectLine _)
    (isCollarProfile_square S) (fun _ => rfl) (square_product_top S)

/-- The collar of the side over the source object is an injective local diffeomorphism onto the
earliest strip. -/
theorem squareInCollar_spec :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (squareInCollar S) ∧
      Function.Injective (squareInCollar S) ∧
      range (squareInCollar S) = {k | (squareVal k).2.1 < squareWidth S} :=
  isLocalDiffeomorph_collar isSmoothDomain_squareVal (isSmoothDomain_sideVal X)
    (swapLine BordismAmbient) (contDiff_swapLine _) (contDiff_swapLine _)
    (isCollarProfile_square S) (fun _ => rfl) (square_product_left S)

/-- The collar of the side over the target object is an injective local diffeomorphism onto the
latest strip. -/
theorem squareOutCollar_spec :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (squareOutCollar S) ∧
      Function.Injective (squareOutCollar S) ∧
      range (squareOutCollar S) = {k | 1 - (squareVal k).2.1 < squareWidth S} :=
  isLocalDiffeomorph_collar isSmoothDomain_squareVal (isSmoothDomain_sideVal Y)
    ((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient))
    ((contDiff_swapLine _).comp (contDiff_reflectLine _))
    ((contDiff_reflectLine _).comp (contDiff_swapLine _))
    (isCollarProfile_square S) (fun _ => rfl) (square_product_right S)

/-- The bottom of the collar of the source is the lower edge. -/
theorem image_squareSourceCollar_bottom :
    squareSourceCollar S '' {p | p.1.1 0 = 0} = {k | (squareVal k).1 = 0} :=
  image_collar_bottom isSmoothDomain_squareVal.injective (Homeomorph.refl SurfaceAmbient)
    (squareWidth_pos S) (isCollarProfile_square S) (fun _ => rfl) (square_product_bottom S)

/-- The bottom of the collar of the target is the upper edge. -/
theorem image_squareTargetCollar_bottom :
    squareTargetCollar S '' {p | p.1.1 0 = 0} = {k | (squareVal k).1 = 1} := by
  refine (image_collar_bottom isSmoothDomain_squareVal.injective
    (reflectLine (ℝ × BordismAmbient)) (squareWidth_pos S) (isCollarProfile_square S)
    (β := squareTargetCollar S) (fun _ => rfl) (square_product_top S)).trans
      (Set.ext fun k => ?_)
  show 1 - (squareVal k).1 = 0 ↔ (squareVal k).1 = 1
  rw [sub_eq_zero, eq_comm]

/-- The bottom of the collar of the side over the source object is the edge of early times. -/
theorem image_squareInCollar_bottom :
    squareInCollar S '' {p | p.1.1 0 = 0} = {k | (squareVal k).2.1 = 0} :=
  image_collar_bottom isSmoothDomain_squareVal.injective (swapLine BordismAmbient)
    (squareWidth_pos S) (isCollarProfile_square S) (fun _ => rfl) (square_product_left S)

/-- The bottom of the collar of the side over the target object is the edge of late times. -/
theorem image_squareOutCollar_bottom :
    squareOutCollar S '' {p | p.1.1 0 = 0} = {k | (squareVal k).2.1 = 1} := by
  refine (image_collar_bottom isSmoothDomain_squareVal.injective
    ((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient)) (squareWidth_pos S)
    (isCollarProfile_square S) (β := squareOutCollar S) (fun _ => rfl)
    (square_product_right S)).trans (Set.ext fun k => ?_)
  show 1 - (squareVal k).2.1 = 0 ↔ (squareVal k).2.1 = 1
  rw [sub_eq_zero, eq_comm]

/-- The boundary of a square is the union of its four edges. -/
theorem boundary_square :
    ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Square S) =
      (squareSourceCollar S '' {p | p.1.1 0 = 0} ∪ squareTargetCollar S '' {p | p.1.1 0 = 0}) ∪
        (squareInCollar S '' {p | p.1.1 0 = 0} ∪ squareOutCollar S '' {p | p.1.1 0 = 0}) := by
  refine Subset.antisymm (fun k hk => ?_) ?_
  · rw [image_squareSourceCollar_bottom, image_squareTargetCollar_bottom,
      image_squareInCollar_bottom, image_squareOutCollar_bottom]
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or] at hne
    have hint : ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint k := by
      refine DomainChart.isInteriorPoint_of_mem_interior (exists_squareChart S)
        DomainChart.squareCoord (normaliseSurface S).toSubmanifold.isSubmanifold k ?_
      rw [interior_prod_eq, interior_prod_eq, interior_univ, interior_Icc]
      exact ⟨⟨lt_of_le_of_ne (squareVal_mem k).2.1.1 (Ne.symm hne.1.1),
        lt_of_le_of_ne (squareVal_mem k).2.1.2 hne.1.2⟩,
        ⟨lt_of_le_of_ne (squareVal_mem k).2.2.1.1 (Ne.symm hne.2.1),
          lt_of_le_of_ne (squareVal_mem k).2.2.1.2 hne.2.2⟩, trivial⟩
    exact (((𝓡∂ 1).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint k).1 hint hk
  · rintro k ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact mem_boundary_collar (squareSourceCollar_spec S).1 hp
    · exact mem_boundary_collar (squareTargetCollar_spec S).1 hp
    · exact mem_boundary_collar (squareInCollar_spec S).1 hp
    · exact mem_boundary_collar (squareOutCollar_spec S).1 hp

/-- The lowest and the highest strip of a square are disjoint. -/
theorem disjoint_squareSourceCollar_squareTargetCollar :
    Disjoint (range (squareSourceCollar S)) (range (squareTargetCollar S)) := by
  rw [(squareSourceCollar_spec S).2.2, (squareTargetCollar_spec S).2.2, Set.disjoint_left]
  intro k hk hk'
  simp only [mem_ofPred_eq] at hk hk'
  linarith [squareWidth_le S]

/-- The earliest and the latest strip of a square are disjoint. -/
theorem disjoint_squareInCollar_squareOutCollar :
    Disjoint (range (squareInCollar S)) (range (squareOutCollar S)) := by
  rw [(squareInCollar_spec S).2.2, (squareOutCollar_spec S).2.2, Set.disjoint_left]
  intro k hk hk'
  simp only [mem_ofPred_eq] at hk hk'
  linarith [squareWidth_le S]

/-- Near the corner of the lower edge and early times the two collars agree. -/
theorem squareSourceCollar_squareInCollar : ∃ η : ℝ, 0 < η ∧
    ∀ (s t : EuclideanHalfSpace 1) (x : X.toSubmanifold.Space),
      s.1 0 < η → t.1 0 < η →
      squareSourceCollar S (s, slabInCollar M (t, x)) =
        squareInCollar S (t, (Unoriented.BordismB.cylinder (pointManifold X)).inCollar (s, x)) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab M).exists_eq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s t x hs ht => Subtype.ext ?_⟩
  show (squareProfile S (halfLineCoord s),
      (slabProfile M (halfLineCoord t), X.toSubmanifold.incl x)) = swapLine BordismAmbient
    (squareProfile S (halfLineCoord t),
      sideVal X ((Unoriented.BordismB.cylinder (pointManifold X)).inCollar (s, x)))
  rw [sideVal_inCollar, h₁ _ (halfLineCoord_nonneg s) (hs.trans_le (min_le_left _ _)),
    h₁ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_left _ _)),
    h₂ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_right _ _))]
  rfl

/-- Near the corner of the lower edge and late times the two collars agree. -/
theorem squareSourceCollar_squareOutCollar : ∃ η : ℝ, 0 < η ∧
    ∀ (s t : EuclideanHalfSpace 1) (y : Y.toSubmanifold.Space),
      s.1 0 < η → t.1 0 < η →
      squareSourceCollar S (s, slabOutCollar M (t, y)) =
        squareOutCollar S (t, (Unoriented.BordismB.cylinder (pointManifold Y)).inCollar (s, y)) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab M).exists_eq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s t y hs ht => Subtype.ext ?_⟩
  show (squareProfile S (halfLineCoord s),
      (1 - slabProfile M (halfLineCoord t), Y.toSubmanifold.incl y)) = swapLine BordismAmbient
    (reflectLine (ℝ × BordismAmbient) (squareProfile S (halfLineCoord t),
      sideVal Y ((Unoriented.BordismB.cylinder (pointManifold Y)).inCollar (s, y))))
  rw [sideVal_inCollar, h₁ _ (halfLineCoord_nonneg s) (hs.trans_le (min_le_left _ _)),
    h₁ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_left _ _)),
    h₂ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_right _ _))]
  rfl

/-- Near the corner of the upper edge and early times the two collars agree. -/
theorem squareTargetCollar_squareInCollar : ∃ η : ℝ, 0 < η ∧
    ∀ (s t : EuclideanHalfSpace 1) (x : X.toSubmanifold.Space),
      s.1 0 < η → t.1 0 < η →
      squareTargetCollar S (s, slabInCollar N (t, x)) =
        squareInCollar S
          (t, (Unoriented.BordismB.cylinder (pointManifold X)).outCollar (s, x)) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_eq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s t x hs ht => Subtype.ext ?_⟩
  show (1 - squareProfile S (halfLineCoord s),
      (slabProfile N (halfLineCoord t), X.toSubmanifold.incl x)) = swapLine BordismAmbient
    (squareProfile S (halfLineCoord t),
      sideVal X ((Unoriented.BordismB.cylinder (pointManifold X)).outCollar (s, x)))
  rw [sideVal_outCollar, h₁ _ (halfLineCoord_nonneg s) (hs.trans_le (min_le_left _ _)),
    h₁ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_left _ _)),
    h₂ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_right _ _))]
  rfl

/-- Near the corner of the upper edge and late times the two collars agree. -/
theorem squareTargetCollar_squareOutCollar : ∃ η : ℝ, 0 < η ∧
    ∀ (s t : EuclideanHalfSpace 1) (y : Y.toSubmanifold.Space),
      s.1 0 < η → t.1 0 < η →
      squareTargetCollar S (s, slabOutCollar N (t, y)) =
        squareOutCollar S
          (t, (Unoriented.BordismB.cylinder (pointManifold Y)).outCollar (s, y)) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_eq
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_eq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s t y hs ht => Subtype.ext ?_⟩
  show (1 - squareProfile S (halfLineCoord s),
      (1 - slabProfile N (halfLineCoord t), Y.toSubmanifold.incl y)) = swapLine BordismAmbient
    (reflectLine (ℝ × BordismAmbient) (squareProfile S (halfLineCoord t),
      sideVal Y ((Unoriented.BordismB.cylinder (pointManifold Y)).outCollar (s, y))))
  rw [sideVal_outCollar, h₁ _ (halfLineCoord_nonneg s) (hs.trans_le (min_le_left _ _)),
    h₁ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_left _ _)),
    h₂ _ (halfLineCoord_nonneg t) (ht.trans_le (min_le_right _ _))]
  rfl

/-- A 2-bordism as a bordism with corners between the slabs of its source and its target. -/
def square : Unoriented.BordismB.TwoBordism (slab M) (slab N) where
  carrier := Square S
  topologicalSpace := inferInstanceAs (TopologicalSpace (Square S))
  t2Space := inferInstanceAs (T2Space (Square S))
  compactSpace := inferInstanceAs (CompactSpace (Square S))
  chartedSpace :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
      (Square S))
  isManifold := inferInstanceAs (IsManifold ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (Square S))
  sourceCollar := squareSourceCollar S
  targetCollar := squareTargetCollar S
  inCollar := squareInCollar S
  outCollar := squareOutCollar S
  isLocalDiffeomorph_sourceCollar := (squareSourceCollar_spec S).1
  injective_sourceCollar := (squareSourceCollar_spec S).2.1
  isLocalDiffeomorph_targetCollar := (squareTargetCollar_spec S).1
  injective_targetCollar := (squareTargetCollar_spec S).2.1
  isLocalDiffeomorph_inCollar := (squareInCollar_spec S).1
  injective_inCollar := (squareInCollar_spec S).2.1
  isLocalDiffeomorph_outCollar := (squareOutCollar_spec S).1
  injective_outCollar := (squareOutCollar_spec S).2.1
  disjoint_range_sourceCollar_targetCollar := disjoint_squareSourceCollar_squareTargetCollar S
  disjoint_range_inCollar_outCollar := disjoint_squareInCollar_squareOutCollar S
  exists_sourceCollar_inCollar := squareSourceCollar_squareInCollar S
  exists_sourceCollar_outCollar := squareSourceCollar_squareOutCollar S
  exists_targetCollar_inCollar := squareTargetCollar_squareInCollar S
  exists_targetCollar_outCollar := squareTargetCollar_squareOutCollar S
  boundary_eq := by
    show ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Square S) = _
    exact boundary_square S

end Bridge.Bord2
