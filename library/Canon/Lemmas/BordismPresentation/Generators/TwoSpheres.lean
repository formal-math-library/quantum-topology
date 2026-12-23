/-
Folded products of two spheres, and what they remember of the way the surface is read backwards.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoClass
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.BordismPresentation.Generators.SmallSurfaces
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Folded products of two spheres

For a surface `P` without ends and a surface `Q` identified with `P` read backwards by `R`, the
product of `P` with a segment is a bordism from the empty cylinder to `P ≫ Q`, the disjoint union
of `P` and `Q`, and it is a folded product through `R`.  Its components join a point of `Q` to
its image under `R`, so its class determines the components to which `R` sends those of `Q`.
For two spheres there are two such identifications, the identity and the exchange, and they
give different folded products.  The clauses of a folded product are written out on points.

## Main definitions

* `BordismPresentation.GeneratorsWitnesses.glueSumDiffeomorph P Q`: over a seam without points
  the glued surface is the disjoint union of the two.
* `BordismPresentation.GeneratorsWitnesses.bentCylinder R hR`: the product of `P` with a segment,
  from the empty cylinder to `P ≫ Q`.
* `BordismPresentation.GeneratorsWitnesses.twoSpheres`, `swapSpheres`: two spheres and their
  exchange.

## Main results

* `exists_foldedProduct_bentCylinder`, `exists_foldedProduct_timeReverse_bentCylinder`: the
  product is a folded product in both directions of time.
* `eq_of_foldedProduct`, `eq_of_foldedProduct_timeReverse`: a class of a product remembers the
  components to which `R` sends those of `Q`.
-/

open BordismB
open Set

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {X Y : ClosedOrientedManifold 1} [IsEmpty Y.carrier]

/-- Over a seam without points the maps of the two pieces give a bijective local
diffeomorphism from the disjoint union to the glued surface. -/
theorem sumElim_glue (P : BordismB X Y) (Q : BordismB Y X) :
    IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞
        (Sum.elim (glueL P Q) (glueR P Q)) ∧
      Function.Bijective (Sum.elim (glueL P Q) (glueR P Q)) := by
  have h := isGluing_glueL_glueR P Q
  refine ⟨isLocalDiffeomorph_sum_iff.2 ⟨fun w => h.isLocalDiffeomorphAt_left w ?_,
    fun w => h.isLocalDiffeomorphAt_right w ?_⟩, ?_, fun x => ?_⟩
  · rintro ⟨p, -, -⟩; exact isEmptyElim p.2
  · rintro ⟨p, -, -⟩; exact isEmptyElim p.2
  · refine h.injective_left.sumElim h.injective_right fun a b e => ?_
    obtain ⟨y, -⟩ := (h.eq_iff a b).1 e
    exact isEmptyElim y
  · rcases glue_cases P Q x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩

/-- Over a seam without points the glued surface is the disjoint union of the two surfaces. -/
def glueSumDiffeomorph (P : BordismB X Y) (Q : BordismB Y X) :
    (P.carrier ⊕ Q.carrier) ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (glue P Q).carrier :=
  (sumElim_glue P Q).1.diffeomorphOfBijective (sumElim_glue P Q).2

/-- The diffeomorphism preserves orientation. -/
theorem preserves_glueSumDiffeomorph (P : BordismB X Y) (Q : BordismB Y X) :
    (P.orientation.sum Q.orientation).Preserves (glue P Q).orientation
      (glueSumDiffeomorph P Q) := by
  have h := isGluing_glueL_glueR P Q
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun w => h.preservesAt_left w ?_, fun w => h.preservesAt_right w ?_⟩
  · rintro ⟨p, -, -⟩; exact isEmptyElim p.2
  · rintro ⟨p, -, -⟩; exact isEmptyElim p.2

variable {P : BordismB X Y} {Q : BordismB Y X}
  (R : Q.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ P.carrier)

/-- The collar of both ends of the product: `P` at the start and `Q`, read through `R`, at the
end. -/
def bentCollar : EuclideanHalfSpace 1 × (glue P Q).carrier → Icc (0 : ℝ) 1 × P.carrier :=
  Manifold.elimCollar (cylinderInCollar P.carrier)
      (cylinderOutCollar P.carrier ∘ Prod.map id R) ∘
    Prod.map id (glueSumDiffeomorph P Q).symm

/-- The collar on the piece `P`. -/
theorem bentCollar_glueL (t : EuclideanHalfSpace 1) (p : P.carrier) :
    bentCollar R (t, glueL P Q p) = cylinderInCollar P.carrier (t, p) := by
  have e : (glueSumDiffeomorph P Q).symm (glueL P Q p) = Sum.inl p :=
    (glueSumDiffeomorph P Q).symm_apply_apply (Sum.inl p)
  simp [bentCollar, e]

/-- The collar on the piece `Q`. -/
theorem bentCollar_glueR (t : EuclideanHalfSpace 1) (q : Q.carrier) :
    bentCollar R (t, glueR P Q q) = cylinderOutCollar P.carrier (t, R q) := by
  have e : (glueSumDiffeomorph P Q).symm (glueR P Q q) = Sum.inr q :=
    (glueSumDiffeomorph P Q).symm_apply_apply (Sum.inr q)
  simp [bentCollar, e]

variable [IsEmpty X.carrier]

/-- The product `[0, 1] × P`, as a bordism from the empty cylinder to `P ≫ Q`: both ends make
the target, the far one read through `R`, and the segment runs away from it. -/
def bentCylinder (hR : Q.orientation.Reverses P.orientation R) :
    TwoBordism (cylinder X) (glue P Q) :=
  haveI := isEmpty_cylinder_carrier X
  { carrier := Icc (0 : ℝ) 1 × P.carrier
    orientation := -((Manifold.Orientation.icc 0 1).prod P.orientation)
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := bentCollar R
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar :=
      isLocalDiffeomorph_collar_comp (glueSumDiffeomorph P Q).symm
        (Manifold.isLocalDiffeomorph_elimCollar isLocalDiffeomorph_cylinderInCollar
          (isLocalDiffeomorph_collar_comp R isLocalDiffeomorph_cylinderOutCollar))
    injective_targetCollar :=
      injective_collar_comp (glueSumDiffeomorph P Q).symm.toEquiv
        (Manifold.injective_elimCollar injective_cylinderInCollar
          (injective_collar_comp R.toEquiv injective_cylinderOutCollar)
          ((range_collar_comp (c := cylinderOutCollar P.carrier) R.toEquiv).symm ▸
            disjoint_range_cylinderCollars))
    reverses_targetCollar := by
      refine Manifold.Orientation.reverses_neg_iff.2 (preserves_collar_comp
        (glueSumDiffeomorph P Q).symm
        (Manifold.Orientation.Preserves.diffeomorph_symm (preserves_glueSumDiffeomorph P Q))
        (Manifold.isLocalDiffeomorph_elimCollar isLocalDiffeomorph_cylinderInCollar
          (isLocalDiffeomorph_collar_comp R isLocalDiffeomorph_cylinderOutCollar))
        (Manifold.Orientation.preserves_elimCollar (preserves_cylinderInCollar P.orientation)
          (preserves_collar_comp R (oA := -P.orientation) hR isLocalDiffeomorph_cylinderOutCollar
            ?_)))
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.neg_preserves_iff.2 (reverses_cylinderOutCollar P.orientation)
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      have h := Manifold.image_elimCollar (cylinderInCollar P.carrier)
        (cylinderOutCollar P.carrier ∘ Prod.map id R) {t : EuclideanHalfSpace 1 | t.1 0 = 0}
      have e₁ := image_collar_comp (c := cylinderOutCollar P.carrier) R.toEquiv
      have e₂ := image_collar_comp (c := Manifold.elimCollar (cylinderInCollar P.carrier)
        (cylinderOutCollar P.carrier ∘ Prod.map id R)) (glueSumDiffeomorph P Q).symm.toEquiv
      have hb : bentCollar R '' {p | p.1.1 0 = 0} =
          cylinderInCollar P.carrier '' {p | p.1.1 0 = 0} ∪
            cylinderOutCollar P.carrier '' {p | p.1.1 0 = 0} :=
        (e₂.trans h).trans (congrArg _ e₁)
      rw [boundary_Icc_prod P.boundary_eq, hb]
      ext z
      simp [Set.mem_image, sideCollar] }

omit [IsEmpty X.carrier] in
/-- The start and the end of the product are the two pieces of the target. -/
theorem bentCollar_zero :
    (∀ p, bentCollar R (0, glueL P Q p) = (⟨0, left_mem_Icc.2 zero_le_one⟩, p)) ∧
      ∀ q, bentCollar R (0, glueR P Q q) = (⟨1, right_mem_Icc.2 zero_le_one⟩, R q) := by
  have h₀ : Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) = 0 := rfl
  refine ⟨fun p => ?_, fun q => ?_⟩
  · rw [bentCollar_glueL]
    exact Prod.ext ((cylinderInCollar_fst_eq_zero_iff _).2 h₀ |> Subtype.ext) rfl
  · rw [bentCollar_glueR]
    exact Prod.ext ((cylinderOutCollar_fst_eq_one_iff _).2 h₀ |> Subtype.ext) rfl

/-- The folding map of the product: the affine change of parameter from `[-1, 2]`. -/
def bentFold (z : ℝ × P.carrier) : Icc (0 : ℝ) 1 × P.carrier :=
  (projIcc 0 1 zero_le_one ((z.1 + 1) / 3), z.2)

omit [IsEmpty X.carrier] [IsEmpty Y.carrier] in
/-- Inside, the folding map is a bijection onto the inside of the product. -/
theorem bijOn_bentFold :
    BijOn (bentFold (P := P)) (Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier)
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior (Icc (0 : ℝ) 1 × P.carrier)) := by
  have hi : ∀ w : Icc (0 : ℝ) 1,
      w ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) ↔ (w : ℝ) ≠ 0 ∧ (w : ℝ) ≠ 1 :=
    fun w => by
    rw [← ModelWithCorners.compl_boundary, boundary_Icc, mem_compl_iff, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact and_congr (not_congr Subtype.ext_iff) (not_congr Subtype.ext_iff)
  rw [ModelWithCorners.interior_prod]
  have hc : ∀ u ∈ Ioo (-1 : ℝ) 2,
      (projIcc (0 : ℝ) 1 zero_le_one ((u + 1) / 3) : ℝ) = (u + 1) / 3 :=
    fun u hu => congrArg Subtype.val (projIcc_of_mem _
      (x := (u + 1) / 3) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, p⟩ ⟨hu, hp⟩
    refine ⟨(hi _).2 ?_, hp⟩
    simp only [bentFold, hc u hu]
    constructor <;> intro h <;> linarith [hu.1, hu.2]
  · rintro ⟨u, p⟩ ⟨hu, -⟩ ⟨v, q⟩ ⟨hv, -⟩ e
    have e₁ := congrArg (fun z : Icc (0 : ℝ) 1 × P.carrier => (z.1 : ℝ)) e
    have e₂ := congrArg Prod.snd e
    simp only [bentFold, hc u hu, hc v hv] at e₁ e₂
    exact Prod.ext (by linarith) e₂
  · rintro ⟨w, p⟩ ⟨hw, hp⟩
    obtain ⟨h0, h1⟩ := (hi w).1 hw
    have hu : (3 * (w : ℝ) - 1) ∈ Ioo (-1 : ℝ) 2 :=
      ⟨by linarith [lt_of_le_of_ne w.2.1 h0.symm], by linarith [lt_of_le_of_ne w.2.2 h1]⟩
    refine ⟨(3 * (w : ℝ) - 1, p), ⟨hu, hp⟩, Prod.ext (Subtype.ext ?_) rfl⟩
    simp only [bentFold, hc _ hu]
    ring

omit [IsEmpty X.carrier] in
/-- The folding map at the two ends. -/
theorem bentFold_ends :
    (∀ p, bentFold (-1, p) = bentCollar R (0, glueL P Q p)) ∧
      ∀ q, bentFold (2, R q) = bentCollar R (0, glueR P Q q) := by
  refine ⟨fun p => ?_, fun q => ?_⟩
  · rw [(bentCollar_zero R).1, bentFold]; norm_num
  · rw [(bentCollar_zero R).2, bentFold]; norm_num

/-- The product is the folded product of `P` through `R` from the cylinder. -/
theorem exists_foldedProduct_bentCylinder (hR : Q.orientation.Reverses P.orientation R) :
    ∃ (W : TwoBordism (cylinder X) (glue P Q)) (k : ℝ × P.carrier → W.carrier),
      TwoBordism.Class.mk W = TwoBordism.Class.mk (bentCylinder R hR) ∧
        (ContinuousOn k (Icc (-1) 2 ×ˢ univ) ∧
          BijOn k (Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier)
            (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier) ∧
          (∀ p, k (-1, p) = W.targetCollar (0, glueInl P Q p)) ∧
          (∀ q, k (2, R q) = W.targetCollar (0, glueInr P Q q)) ∧
          ∀ u ∈ Icc (-1 : ℝ) 2, ∀ y : Y.carrier,
            k (u, P.outCollar (0, y)) = W.targetCollar (0, glueInl P Q (P.outCollar (0, y)))) ∧
        ∀ (v : Icc (0 : ℝ) 1) (x : X.carrier),
          k (-v, P.inCollar (0, x)) =
            W.inCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (v, P.inCollar (0, x)) =
            W.sourceCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (1 + v, P.inCollar (0, x)) =
            W.outCollar (0, (cylinderDiffeomorph X).symm (v, x)) :=
  ⟨bentCylinder R hR, bentFold, rfl,
    ⟨((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd).continuousOn, bijOn_bentFold,
      (bentFold_ends R).1, (bentFold_ends R).2, fun _ _ y => isEmptyElim y⟩,
    fun _ x => isEmptyElim x⟩

/-- Read backwards in time the product is the folded product towards the cylinder. -/
theorem exists_foldedProduct_timeReverse_bentCylinder
    (hR : Q.orientation.Reverses P.orientation R) :
    ∃ (W : TwoBordism (glue P Q) (cylinder X)) (k : ℝ × P.carrier → W.carrier),
      TwoBordism.Class.mk W = TwoBordism.Class.mk (timeReverse (bentCylinder R hR)) ∧
        (ContinuousOn k (Icc (-1) 2 ×ˢ univ) ∧
          BijOn k (Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier)
            (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier) ∧
          (∀ p, k (-1, p) = W.sourceCollar (0, glueInl P Q p)) ∧
          (∀ q, k (2, R q) = W.sourceCollar (0, glueInr P Q q)) ∧
          ∀ u ∈ Icc (-1 : ℝ) 2, ∀ y : Y.carrier,
            k (u, P.outCollar (0, y)) = W.sourceCollar (0, glueInl P Q (P.outCollar (0, y)))) ∧
        ∀ (v : Icc (0 : ℝ) 1) (x : X.carrier),
          k (v - 1, P.inCollar (0, x)) =
            W.inCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (v, P.inCollar (0, x)) =
            W.targetCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (2 - v, P.inCollar (0, x)) =
            W.outCollar (0, (cylinderDiffeomorph X).symm (v, x)) :=
  ⟨timeReverse (bentCylinder R hR), bentFold, rfl,
    ⟨((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd).continuousOn, bijOn_bentFold,
      (bentFold_ends R).1, (bentFold_ends R).2, fun _ _ y => isEmptyElim y⟩,
    fun _ x => isEmptyElim x⟩

omit [IsEmpty X.carrier] [IsEmpty Y.carrier] in
/-- Along the product a function on the components of `P` is constant. -/
theorem eq_of_continuousOn {f : P.carrier → Bool} (hf : Continuous f) {Ω : Type}
    [TopologicalSpace Ω] {ψ : Ω → Icc (0 : ℝ) 1 × P.carrier} (hψ : Continuous ψ)
    {k : ℝ × P.carrier → Ω} (hk : ContinuousOn k (Icc (-1) 2 ×ˢ univ)) {p a b : P.carrier}
    (ha : (ψ (k (-1, p))).2 = a) (hb : (ψ (k (2, p))).2 = b) : f a = f b := by
  have h := (isPreconnected_Icc (a := (-1 : ℝ)) (b := 2)).constant
    (f := fun u : ℝ => f (ψ (k (u, p))).2)
    ((hf.comp (continuous_snd.comp hψ)).comp_continuousOn
      (hk.comp (f := fun u : ℝ => (u, p)) (by fun_prop) fun u hu => ⟨hu, trivial⟩))
    (x := -1) (left_mem_Icc.2 (by norm_num)) (y := 2) (right_mem_Icc.2 (by norm_num))
  simpa [ha, hb] using h

/-- A class of a product which is a folded product through `R₁` as well sends each point of `Q`
to the same component as `R` does. -/
theorem eq_of_foldedProduct (hR : Q.orientation.Reverses P.orientation R)
    {R₁ : Q.carrier → P.carrier}
    {W : TwoBordism (cylinder X) (glue P Q)} {k : ℝ × P.carrier → W.carrier}
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.mk (bentCylinder R hR))
    (hk : ContinuousOn k (Icc (-1) 2 ×ˢ univ))
    (hl : ∀ p, k (-1, p) = W.targetCollar (0, glueInl P Q p))
    (hr : ∀ q, k (2, R₁ q) = W.targetCollar (0, glueInr P Q q)) {f : P.carrier → Bool}
    (hf : Continuous f) (q : Q.carrier) : f (R₁ q) = f (R q) := by
  obtain ⟨ψ, -, ε, hε, -, ht, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hW
  refine eq_of_continuousOn hf ψ.continuous hk (p := R₁ q) ?_ ?_
  · rw [hl, ht _ hε]
    exact congrArg Prod.snd ((bentCollar_zero R).1 _)
  · rw [hr, ht _ hε]
    exact congrArg Prod.snd ((bentCollar_zero R).2 _)

/-- The same for a product read backwards in time. -/
theorem eq_of_foldedProduct_timeReverse (hR : Q.orientation.Reverses P.orientation R)
    {R₁ : Q.carrier → P.carrier} {W : TwoBordism (glue P Q) (cylinder X)}
    {k : ℝ × P.carrier → W.carrier}
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.mk (timeReverse (bentCylinder R hR)))
    (hk : ContinuousOn k (Icc (-1) 2 ×ˢ univ))
    (hl : ∀ p, k (-1, p) = W.sourceCollar (0, glueInl P Q p))
    (hr : ∀ q, k (2, R₁ q) = W.sourceCollar (0, glueInr P Q q)) {f : P.carrier → Bool}
    (hf : Continuous f) (q : Q.carrier) : f (R₁ q) = f (R q) := by
  obtain ⟨ψ, -, ε, hε, hs, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hW
  refine eq_of_continuousOn hf ψ.continuous hk (p := R₁ q) ?_ ?_
  · rw [hl, hs _ hε]
    exact congrArg Prod.snd ((bentCollar_zero R).1 _)
  · rw [hr, hs _ hε]
    exact congrArg Prod.snd ((bentCollar_zero R).2 _)

/-! ### Two spheres -/

/-- Two spheres. -/
def twoSpheres : BordismB ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1))
    ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1)) :=
  BordismB.sum closedSphere closedSphere

/-- The exchange of two spheres, from the two reversed spheres to the two spheres. -/
def swapSpheres :
    twoSpheres.reverse.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      twoSpheres.carrier :=
  Diffeomorph.sumComm (𝓡∂ (1 + 1)) closedSphere.carrier ∞ closedSphere.carrier

/-- The identity and the exchange both reverse orientation. -/
theorem reverses_twoSpheres :
    twoSpheres.reverse.orientation.Reverses twoSpheres.orientation
        (Diffeomorph.refl (𝓡∂ (1 + 1)) twoSpheres.carrier ∞) ∧
      twoSpheres.reverse.orientation.Reverses twoSpheres.orientation swapSpheres := by
  constructor
  · exact Manifold.Orientation.neg_reverses_iff.2
      (Manifold.Orientation.preserves_diffeomorph_refl twoSpheres.orientation)
  · exact Manifold.Orientation.neg_reverses_iff.2 (Manifold.Orientation.preserves_sumSwap _ _)

/-- Their inverses reverse orientation. -/
theorem reverses_twoSpheres_symm :
    twoSpheres.orientation.Reverses twoSpheres.reverse.orientation
        (Diffeomorph.refl (𝓡∂ (1 + 1)) twoSpheres.carrier ∞).symm ∧
      twoSpheres.orientation.Reverses twoSpheres.reverse.orientation swapSpheres.symm :=
  ⟨Manifold.Orientation.reverses_neg_iff.2
      (Manifold.Orientation.preserves_diffeomorph_refl twoSpheres.orientation),
    Manifold.Orientation.reverses_neg_iff.2 (Manifold.Orientation.preserves_sumSwap _ _)⟩

/-- The sphere on which a point lies. -/
def whichSphere : twoSpheres.carrier → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The sphere on which a point lies is locally constant. -/
theorem continuous_whichSphere : Continuous whichSphere :=
  continuous_const.sumElim continuous_const

/-- No identification keeps the spheres and has an inverse which exchanges them. -/
theorem not_forall_whichSphere
    (R : twoSpheres.reverse.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      twoSpheres.carrier)
    (h : ∀ q, whichSphere (R q) = whichSphere q)
    (h' : ∀ p, whichSphere (R.symm p) = whichSphere (swapSpheres.symm p)) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty closedSphere.carrier)
  have e := (congrArg whichSphere (R.symm_apply_apply (Sum.inl x))).symm.trans
    (h' (R (Sum.inl x)))
  have h₀ := h (Sum.inl x)
  revert e h₀
  generalize R (Sum.inl x) = z
  rcases z with a | a <;> intro e h₀
  · exact Bool.false_ne_true e
  · exact Bool.false_ne_true h₀.symm

end BordismPresentation.GeneratorsWitnesses
