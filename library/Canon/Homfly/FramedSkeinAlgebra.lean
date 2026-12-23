/-
The framed HOMFLYPT skein algebra of an oriented surface.
-/
import Canon.Homfly.FramedSkeinMap
import Canon.Skein.Algebra

/-!
# The framed HOMFLYPT skein algebra of an oriented surface

The framed HOMFLYPT skein of a thickened surface `F × ℝ` is an algebra: the product of two links
is the first placed above the second, and the empty link is the unit.  In it a small flat circle is
`δ` times the unit, the value of the unknot.

## Main definitions

* `Homfly.FramedSkeinAlgebra.mul`: the stacking product as a bilinear map.
* The instances `Ring` and `Algebra R` on `Homfly.FramedSkein (Skein.thickenedOrientation o) a z δ`,
  for which `Homfly.FramedSkeinAlgebra o a z δ` is a shorter name.
-/


noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set Function
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {R : Type*} [CommRing R]

/-- The framed HOMFLYPT skein of the thickened surface `F × ℝ` of an oriented surface `F`, under
the name it bears as an algebra: `Homfly.FramedSkein` of the product with the whole line, the
surface first.  Its relations are the switch and framing relations together with the value `δ` of a
split flat circle; the latter makes a small unknot `δ` times the empty link, as in the meridian
evaluation `ev(P₁) 1` of Morton and Samuelson.  Stacking, `Homfly.FramedSkeinAlgebra.mul`, makes it
an `R`-algebra whose unit is the class of the empty link.

See more: morton-samuelson-homflypt-skein-algebra p.9
See more: morton-samuelson-homflypt-skein-algebra p.18
See more: ekholm-shende-skeins-branes p.12
Convention: the carrier H(F) = H(F×I) of the algebra, with product `mul`, 1 = ∅. Sources differ: MS print 2 relations, ES a 3rd, unknot δ = (a-a⁻¹)/z, new in connected F only beside ∅ (p.18 ev(P₁)·1): added. Any scalars, z maybe no unit (source: v⁻¹, s-s⁻¹); zδ-a+a⁻¹ kills non-empty links. Interval: the line.
-/
abbrev FramedSkeinAlgebra (o : Manifold.Orientation I F) (a z δ : R) : Type _ :=
  FramedSkein (thickenedOrientation o) a z δ

namespace FramedSkeinAlgebra

variable (o : Manifold.Orientation I F) (a z δ : R)

/-- The class in the skein algebra of a formal linear combination of links. -/
def ofLinks (x : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) →₀ R) : FramedSkeinAlgebra o a z δ :=
  Submodule.Quotient.mk x

/-- The class of a multiple of one link. -/
theorem ofLinks_single {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (c : R) :
    ofLinks o a z δ (Finsupp.single (OrientedLinkClass.mk b hb) c) =
      c • FramedSkein.mk _ _ _ _ b hb := by
  rw [← Finsupp.smul_single_one]
  rfl

variable [T2Space F]

/-- The product of the framed HOMFLYPT skein algebra of a surface, as a bilinear map on the framed
skein of the thickened surface: the classes of two links go to the class of the first pushed up to
positive heights together with the second pushed down to negative heights.

See more: morton-samuelson-homflypt-skein-algebra p.9
See more: morton-samuelson-homflypt-skein-algebra p.18
See more: ekholm-shende-skeins-branes p.12
Convention: the first factor lies above the second; the interval is the whole line, not `[0, 1]`; sources differ on a third relation: in `FramedSkein` an unknot in a ball is δ times the rest, as in Ekholm-Shende, also beside ∅, Morton-Samuelson's value ev(P₁)·1, left open by their two relations.
-/
def mul : FramedSkein (thickenedOrientation o) a z δ →ₗ[R]
    FramedSkein (thickenedOrientation o) a z δ →ₗ[R] FramedSkein (thickenedOrientation o) a z δ :=
  FramedSkein.pushUnion (j := Prod.map (id : F → F) Height.up)
    (j' := Prod.map (id : F → F) Height.down) _ _ _
    (contMDiff_id.prodMap Height.contDiff_up.contMDiff)
    (injective_id.prodMap (Height.injective_of_deriv_pos Height.deriv_up_pos))
    (thickenedOrientation_preserves_prodMap_id o Height.differentiable_up Height.deriv_up_pos)
    (contMDiff_id.prodMap Height.contDiff_down.contMDiff)
    (injective_id.prodMap (Height.injective_of_deriv_pos Height.deriv_down_pos))
    (thickenedOrientation_preserves_prodMap_id o Height.differentiable_down Height.deriv_down_pos)
    (Set.disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ =>
      Height.up_ne_down _ _ (congrArg Prod.snd (hx.trans hy.symm)))

/-- The product of the classes of two links is the class of their stack. -/
theorem mul_mk {n n' : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (b' : Fin n' → ℝ × ℝ → F × ℝ) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') :
    mul o a z δ (FramedSkein.mk _ a z δ b hb) (FramedSkein.mk _ a z δ b' hb') =
      FramedSkein.mk _ a z δ
        (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
          fun i p => ((b' i p).1, Height.down (b' i p).2)) (hb.stack hb') :=
  FramedSkein.pushUnion_mk ..

/-- The class of the empty link. -/
def empty : FramedSkein (thickenedOrientation o) a z δ :=
  FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _)

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [T2Space F] in
/-- A family of bands moved by a height change has the same isotopy class. -/
theorem mk_heightChange {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    OrientedLinkClass.mk (fun i p => ((b i p).1, h (b i p).2)) (hb.prodMap_id hh hd) =
      OrientedLinkClass.mk b hb :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => ((b i p).1, Height.mix h id u (b i p).2), Equiv.refl _, fun _ => 1,
      fun i => Height.contMDiff_family_vector (Height.contDiff_mix hh contDiff_id)
        (Skein.contMDiff_const_family (hb.1 i)),
      fun u _ => hb.prodMap_id (Height.contDiff_mix_apply hh contDiff_id u)
        (Height.deriv_mix_pos (hh.differentiable (by simp)) differentiable_id hd
          Height.deriv_id_pos u),
      fun _ => abs_one,
      by funext i p; simp [Height.mix_zero],
      fun i s t => by simp [Height.mix_one]⟩)

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [T2Space F] in
/-- The two ways of stacking three families of bands have the same isotopy class. -/
theorem mk_stack_assoc {n₁ n₂ n₃ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → F × ℝ}
    {b₂ : Fin n₂ → ℝ × ℝ → F × ℝ} {b₃ : Fin n₃ → ℝ × ℝ → F × ℝ}
    (hb₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₁) (hb₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₂)
    (hb₃ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₃) :
    OrientedLinkClass.mk _ ((hb₁.stack hb₂).stack hb₃) =
      OrientedLinkClass.mk _ (hb₁.stack (hb₂.stack hb₃)) := by
  have htop : ∀ u, ContDiff ℝ ∞ (Height.assocTop u) := fun u =>
    Height.contDiff_mix_apply (Height.contDiff_up.comp Height.contDiff_up) Height.contDiff_up u
  have hmid : ∀ u, ContDiff ℝ ∞ (Height.assocMid u) := fun u =>
    Height.contDiff_mix_apply (Height.contDiff_up.comp Height.contDiff_down)
      (Height.contDiff_down.comp Height.contDiff_up) u
  have hbot : ∀ u, ContDiff ℝ ∞ (Height.assocBot u) := fun u =>
    Height.contDiff_mix_apply Height.contDiff_down
      (Height.contDiff_down.comp Height.contDiff_down) u
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (Fin.append
        (fun i p => ((b₁ i p).1, Height.assocTop u (b₁ i p).2))
        (fun i p => ((b₂ i p).1, Height.assocMid u (b₂ i p).2)))
        (fun i p => ((b₃ i p).1, Height.assocBot u (b₃ i p).2)),
      finCongr (Nat.add_assoc _ _ _), fun _ => 1,
      contMDiff_append_family
        (G := fun u => Fin.append (fun i p => ((b₁ i p).1, Height.assocTop u (b₁ i p).2))
          (fun i p => ((b₂ i p).1, Height.assocMid u (b₂ i p).2)))
        (G' := fun u i p => ((b₃ i p).1, Height.assocBot u (b₃ i p).2))
        (contMDiff_append_family (G := fun u i p => ((b₁ i p).1, Height.assocTop u (b₁ i p).2))
          (G' := fun u i p => ((b₂ i p).1, Height.assocMid u (b₂ i p).2))
          (fun i => Height.contMDiff_family_vector Height.contDiff_assocTop
            (Skein.contMDiff_const_family (hb₁.1 i)))
          fun i => Height.contMDiff_family_vector Height.contDiff_assocMid
            (Skein.contMDiff_const_family (hb₂.1 i)))
        fun i => Height.contMDiff_family_vector Height.contDiff_assocBot
          (Skein.contMDiff_const_family (hb₃.1 i)),
      fun u _ => ?_, fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · refine (hb₁.append_prodMap_id hb₂ (htop u) (Height.deriv_assocTop_pos u) (hmid u)
      (Height.deriv_assocMid_pos u) (Height.assocTop_ne_assocMid u)).append
      (hb₃.prodMap_id (hbot u) (Height.deriv_assocBot_pos u)) ?_
    rw [bandSet_append, Set.disjoint_union_left]
    exact ⟨disjoint_bandSet_prodMap_id b₁ b₃ (Height.assocTop_ne_assocBot u),
      disjoint_bandSet_prodMap_id b₂ b₃ (Height.assocMid_ne_assocBot u)⟩
  · funext i p
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases <;>
        simp [Height.assocTop_zero, Height.assocMid_zero]
    | right i => simp [Height.assocBot_zero]
  · induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.castAdd n₂ i)) =
            Fin.castAdd (n₂ + n₃) i := Fin.ext rfl
        simp [hi, Height.assocTop_one]
      | right i =>
        have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.natAdd n₁ i)) =
            Fin.natAdd n₁ (Fin.castAdd n₃ i) := Fin.ext rfl
        simp [hi, Height.assocMid_one]
    | right i =>
      have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.natAdd (n₁ + n₂) i) =
          Fin.natAdd n₁ (Fin.natAdd n₂ i) := Fin.ext (Nat.add_assoc _ _ _)
      simp [hi, Height.assocBot_one]

/-- The empty link is a left unit of the stacking product. -/
theorem empty_mul (x : FramedSkein (thickenedOrientation o) a z δ) :
    mul o a z δ (empty o a z δ) x = x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := LinearMap.id) fun n b hb => ?_) x
  refine (mul_mk o a z δ _ _ b hb).trans (FramedSkein.mk_congr _ a z δ ?_)
  exact (OrientedLinkClass.mk_eq_of_reindex _
    (hb.prodMap_id Height.contDiff_down Height.deriv_down_pos) (finCongr (Nat.zero_add n))
    fun i => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        rw [Fin.append_right]
        exact congrArg (fun k p => ((b k p).1, Height.down (b k p).2))
          (Fin.ext (by simp))).trans
    (mk_heightChange hb Height.contDiff_down Height.deriv_down_pos)

/-- The empty link is a right unit of the stacking product. -/
theorem mul_empty (x : FramedSkein (thickenedOrientation o) a z δ) :
    mul o a z δ x (empty o a z δ) = x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (f := (mul o a z δ).flip (empty o a z δ))
    (g := LinearMap.id) fun n b hb => ?_) x
  refine (mul_mk o a z δ b hb _ _).trans (FramedSkein.mk_congr _ a z δ ?_)
  exact (OrientedLinkClass.mk_eq_of_reindex _
    (hb.prodMap_id Height.contDiff_up Height.deriv_up_pos) (finCongr (Nat.add_zero n))
    fun i => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; rfl
      | right i => exact i.elim0).trans
    (mk_heightChange hb Height.contDiff_up Height.deriv_up_pos)

/-- The stacking product is associative. -/
theorem mul_mul (x y w : FramedSkein (thickenedOrientation o) a z δ) :
    mul o a z δ (mul o a z δ x y) w = mul o a z δ x (mul o a z δ y w) := by
  have h : (LinearMap.llcomp R _ _ _ (mul o a z δ)).comp (mul o a z δ) =
      (((LinearMap.llcomp R _ _ _).flip (mul o a z δ)).comp
        ((LinearMap.llcomp R _ _ _).comp (mul o a z δ))) := by
    refine FramedSkein.hom_ext fun n₁ b₁ hb₁ => FramedSkein.hom_ext fun n₂ b₂ hb₂ =>
      FramedSkein.hom_ext fun n₃ b₃ hb₃ => ?_
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.flip_apply, mul_mk]
    exact FramedSkein.mk_congr _ a z δ (mk_stack_assoc hb₁ hb₂ hb₃)
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) w

/-- The framed HOMFLYPT skein of a thickened surface is a ring under stacking, with the class of
the empty link as unit. -/
instance instRing : Ring (FramedSkein (thickenedOrientation o) a z δ) where
  mul x y := mul o a z δ x y
  one := empty o a z δ
  left_distrib x y w := map_add (mul o a z δ x) y w
  right_distrib x y w := LinearMap.map_add₂ (mul o a z δ) x y w
  zero_mul x := LinearMap.map_zero₂ (mul o a z δ) x
  mul_zero x := map_zero (mul o a z δ x)
  mul_assoc := mul_mul o a z δ
  one_mul := empty_mul o a z δ
  mul_one := mul_empty o a z δ

/-- The skein algebra is an algebra over the coefficients. -/
instance instAlgebra : Algebra R (FramedSkein (thickenedOrientation o) a z δ) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul o a z δ) r x y)
    (fun r x y => map_smul (mul o a z δ x) r y)

end FramedSkeinAlgebra

end Homfly
