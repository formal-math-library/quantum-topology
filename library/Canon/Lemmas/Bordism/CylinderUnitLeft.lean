/-
Gluing a cylinder to the incoming end of a bordism gives back the bordism.
-/
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.Bordism.GluingUnit

/-!
# The left unit law for gluing of bordisms

Let `W` be a bordism from `M` to `N`, and let `C` be a bordism from `M` to itself which is a
cylinder: it is diffeomorphic to `[0, 1] × M` in such a way that its collars become the standard
collars `BordismB.cylinderInCollar` and `BordismB.cylinderOutCollar`.  Then `W` itself, with
suitable maps `C → W` and `W → W`, is a gluing of `C` and `W` along `M` in the sense of
`BordismB.IsGluing`.

The map `W → W` pushes the in-collar `[0, ∞) × M` of `W` into itself, so that its end `t = 0`
lands on the level `t = 1`.  The map `C → W` fills the part `t ≤ 1` of the collar by the
cylinder, reparametrised so that the in-collar of the cylinder becomes that of `W`: the point
`(u, x)` goes to the collar point with coordinates `(β u, x)`, for a cylinder reparametrisation
`β`.  This is an instance of `BordismB.exists_isGluing_of_chart_left`.  No hypothesis on the
orientation of `C` is needed: it is determined by the collars.

## Main result

* `BordismB.exists_isGluing_cylinder_left`: the left unit law in recognition form.
-/

open scoped ContDiff Topology Manifold
open Set Manifold Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **Left unit law, with the maps.**  The cylinder goes into the part `t ≤ 1` of the in-collar
by a cylinder reparametrisation `β`, and `W` is squeezed along its in-collar by `Φ`. -/
theorem isGluing_cylinder_left (W : BordismB M N) (C : BordismB M M)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p)
    {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ)
    (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) (hΦR : ∀ t, 3 ≤ t → Φ t = t) :
    IsGluing C W W (W.inCollar ∘ fun w => (halfLineMk (β (e w).1), (e w).2))
      (collarTwist W.inCollar Φ) := by
  refine isGluing_of_chart_left W C (fun w => (halfLineMk (β (e w).1), (e w).2))
    (a := 1) one_pos ?_ ?_ ?_ ?_ ?_ ?_ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)
  · -- continuity
    exact (continuous_halfLineMk.comp (hβ.contDiff.continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp e.continuous)))).prodMk
        (continuous_snd.comp e.continuous)
  · -- injectivity
    intro w w' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := congrArg halfLineCoord h1
    rw [halfLineCoord_mk_of_nonneg (hβ.nonneg (e w).1.2.1),
      halfLineCoord_mk_of_nonneg (hβ.nonneg (e w').1.2.1)] at h3
    have h4 : ((e w).1 : ℝ) = (e w').1 := hβ.strictMono.injective h3
    exact e.injective (Prod.ext (Subtype.ext h4) h2)
  · -- the range is the part `t ≤ 1`
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      change halfLineCoord (halfLineMk (β (e w).1)) ≤ 1
      rw [halfLineCoord_mk_of_nonneg (hβ.nonneg (e w).1.2.1)]
      exact hβ.le_one (e w).1.2.2
    · intro hq
      have hq' : halfLineCoord q.1 ≤ 1 := hq
      obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := halfLineCoord q.1) ⟨halfLineCoord_nonneg _, hq'⟩
      refine ⟨e.symm (⟨u, hu⟩, q.2), ?_⟩
      change (halfLineMk (β (e (e.symm (⟨u, hu⟩, q.2))).1), (e (e.symm (⟨u, hu⟩, q.2))).2) = q
      rw [e.apply_symm_apply]
      refine Prod.ext ?_ rfl
      change halfLineMk (β u) = q.1
      rw [hβu, halfLineMk_coord]
  · -- local diffeomorphism away from the outgoing boundary of the cylinder
    intro w hw
    have h1 : ((e w).1 : ℝ) < 1 := lt_of_le_of_ne (e w).1.2.2 fun h =>
      hw ((mem_outCollar_image_iff_of_cylinder C e hout w).2 h)
    exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × M.carrier)
      (e.isLocalDiffeomorph w) (hβ.isLocalDiffeomorphAt_prod h1)
  · -- the out-collar of the cylinder is turned upside down
    refine ⟨1 / 14, by norm_num, fun s x hs hs' => ?_⟩
    rw [hout]
    refine Prod.ext ?_ rfl
    change halfLineMk (β ((cylinderOutCollar M.carrier (halfLineMk s, x)).1 : ℝ)) =
      halfLineMk (1 - s)
    rw [cylinderOutCollar_fst]
    change halfLineMk (β (1 - collarProfile (halfLineCoord (halfLineMk s)))) = halfLineMk (1 - s)
    rw [halfLineCoord_mk_of_nonneg hs, hβ.apply_one_sub_collarProfile hs hs'.le]
  · -- the in-collar of the cylinder is restored
    refine ⟨1 / 14, by norm_num, fun p hp => ?_⟩
    rw [hin]
    refine Prod.ext ?_ rfl
    change halfLineMk (β ((cylinderInCollar M.carrier p).1 : ℝ)) = p.1
    rw [cylinderInCollar_fst, hβ.apply_collarProfile (halfLineCoord_nonneg _) (le_of_lt hp),
      halfLineMk_coord]

/-- The left unit law for gluing, in recognition form: if the carrier of the bordism `C` from
`M` to itself is diffeomorphic to `[0, 1] × M`, its collars becoming the standard collars of the
cylinder, then every bordism `W` out of `M` is a gluing of `C` and `W`. -/
theorem exists_isGluing_cylinder_left (W : BordismB M N) (C : BordismB M M)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p) :
    ∃ (j₁ : C.carrier → W.carrier) (j₂ : W.carrier → W.carrier), IsGluing C W W j₁ j₂ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  exact ⟨_, _, isGluing_cylinder_left W C e hin hout hβ Φ hmono hΦ0 fun t ht =>
    hΦR t (by linarith)⟩

end BordismB
