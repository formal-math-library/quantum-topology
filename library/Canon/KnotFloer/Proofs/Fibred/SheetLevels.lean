/-
The centre of the levels at a knot end, from the type of the Seifert surface.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.KernelMap
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.KnotSheet
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.LevelMap
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetData
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetLog
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.KnotFloer.Proofs.Fibred.SheetType
import Canon.Lemmas.KnotFloer.GenusDetection.CentringBound
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.CircleSwap
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeOrientable

/-!
# The centre of the levels at a knot end

The sheet of the exterior of a Seifert surface has the type of the surface, so it is orientable
(`Surface.IsOfType.isOrientable`).  With it the centre of the levels of a knot end is at least
the genus.

The proof is that of `Canon.Sutured.KnotEnd.genus_le_centre`, with this source of the orientation.
It stands here since the module of that theorem orients the sheet through
`Canon.Lemmas.Manifold.Orientation.Coorientation`, and that module cannot be imported together
with the elliptisation theorem: both declare `Manifold.CarriesOrientation.eq_left`, with
different binders.

## Main results

* `Canon.Sutured.KnotEnd.genus_le_levelCentre`: the centre is at least the genus
-/

noncomputable section

open Set Filter Function Topology
open HeegaardFloer.ClassMaslov (cornerSign)
open scoped Manifold ContDiff DirectSum

namespace Canon.Sutured

namespace KnotEnd

open SideFlow (mid)

variable {K : Knot} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (C : KnotEnd K E φ τ)

section Centre

variable
  {G : FilledFlow (M := { carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 })
    C.link C.exteriorFlow}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

open Classical in
/-- **The centre is at least the genus.** -/
theorem genus_le_levelCentre {F : SeifertSurface K.1} (hX : IsSurfaceExterior F τ E φ) {g : ℕ}
    (hg : F.HasGenus g) (hD : D.IsSpanned) [Fintype D.Generator]
    {σ σ' : D.Generator → Fin D.d → Circle} {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (σ' x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (hne : ∑ x, (cornerSign D.lower D.upper (σ x) (σ' x) (ρ x) : ℤ) ≠ 0) {c : ℤ}
    (hsymm : ∀ t : ℚ, t ≠ 0 →
      ∑ x, ((cornerSign D.lower D.upper (σ x) (σ' x) (ρ x) : ℤ) : ℚ) *
          t ^ (c - (Finset.univ.filter fun j => D.lower j (σ x j) ∈
            range fun k => R.back (C.motion 1 (C.sheetFlow.saddle k))).card) =
        ∑ x, ((cornerSign D.lower D.upper (σ x) (σ' x) (ρ x) : ℤ) : ℚ) *
          t ^ (-(c - (Finset.univ.filter fun j => D.lower j (σ x j) ∈
            range fun k => R.back (C.motion 1 (C.sheetFlow.saddle k))).card : ℤ))) :
    (g : ℤ) ≤ c := by
  have hφ := hX.isSheet
  set S := C.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}
  have hh := C.isExteriorSide.contMDiff_height.continuous
  obtain ⟨Cr, ν, hC, hν⟩ := FloerAnalysis.GenusDetection.exists_crossings D
  obtain ⟨u, v, hud, hvd, hu0, hv0, hu, hv⟩ :=
    FloerAnalysis.GenusDetection.exists_pairingMaps_isDualMap D hC hν
  have hsign : ∀ a b t θ, D.lower a t = D.upper b (Circle.exp θ) → ∀ᶠ w in 𝓝[≠] θ,
      ((ν (D.lower a t) : ℤ) : ℝ) * (w - θ) * (u a (D.upper b (Circle.exp w)) : ℂ).im < 0 :=
    fun a b t θ h => by
      simpa [hν a b t _ h] using
        (hud a).sign_change ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩
          (D.isCurveFamily_upper.contMDiff b) t (Circle.exp θ) h (D.crosses a b _ _ h) θ rfl
  obtain ⟨_, hsurf⟩ := hφ.exists_isSheetSurface
  have := hsurf.isManifold
  obtain ⟨o₂⟩ := (hX.sheet_isOfType hg).isOrientable
  obtain ⟨p, W, hp', -, hpA, hpB, hWA, hWB, hΩ, hlower, hupper, hanti, hkill⟩ :=
    R.exists_sheetData (C.motion 1) hsurf hφ o₂ (hX.sheet_isOfType hg) hh (C.isSection hφ)
      (fun x h0 h1 => (C.rate_im_pos hφ h0 h1).ne') C.contMDiff_endSign C.sheetFlow
      (C.lowIndex_mem_range R hφ) (C.highIndex_mem_range R hφ)
      (fun h0 h1 => C.back_motion_mem_lower_mid_iff R hφ h0 h1)
      (fun h0 h1 => C.back_motion_mem_upper_mid_iff R hφ h0 h1) hν hud hvd
  have hp : ∀ j t, p j t ∈ R.back '' S := fun j t => by
    obtain ⟨x, hx, e⟩ := hp' j ⟨t, rfl⟩
    exact ⟨C.motion 1 x, ⟨x, hx, rfl⟩, e⟩
  -- the map that gives the levels has degree zero along the loops
  obtain ⟨Φ, b, hb, hb₂, hnear, hl, hr, hP, hre⟩ := C.exists_circleMap hX
  let m : Fin D.k := ⟨0, by simp [R.k_eq]⟩
  obtain ⟨U, w, hU, hdisp, hlow, hupp, -, hdeg⟩ := R.exists_levelMap hh C.preservesOrientation
    one_half_pos Φ hb hb₂ hnear (fun i x hx _ => hl i x hx) (fun j x hx _ => hr j x hx)
    (fun i j => ∃ k, i = C.lo (mid k) ∧ j = C.hi (mid k)) (fun i j x hx _ => hP i j x hx) m
  have hoffK : ∀ x ∈ S, x ∈ (range (C.link.toCircle 0))ᶜ := by
    rintro x hx ⟨t, rfl⟩
    exact (G.knot_outside t).not_gt ((C.isSection hφ).pos _ hx)
  have hloop : ∀ j (δ : C(Circle, U)), (∀ t, (δ t : D.Surface) = p j t) →
      Circle.degree (w.comp δ) = 0 := fun j δ hδ => by
    have hι := R.isOpenEmbedding_sheetFoot hh (C.isSection hφ)
    choose x hx e using hp j
    have hc : Continuous fun t => (⟨x t, hx t⟩ : S) := hι.isInducing.continuous_iff.2 (by
      rw [show ⇑(R.sheetFoot hh (C.isSection hφ)) ∘ (fun t => (⟨x t, hx t⟩ : S)) = p j from
        funext e]
      exact (p j).continuous)
    let γ : C(Circle, ↥(range (C.link.toCircle 0))ᶜ) :=
      ⟨fun t => ⟨x t, hoffK _ (hx t)⟩, (continuous_subtype_val.comp hc).subtype_mk _⟩
    rw [hdeg γ δ fun t =>
      ⟨G.mem_range_of_section hh (C.isSection hφ) (hx t), (hδ t).trans (e t).symm⟩]
    refine Circle.degree_eq_zero_of_missed (Φ.comp γ) 1 fun t ht => ?_
    obtain ⟨y, ⟨hy, hy1⟩, hyx⟩ := hx t
    have h' := hre y (hyx ▸ hoffK _ (hx t)) hy hy1
    simp only [hyx] at h'
    rw [show Φ ⟨x t, hoffK _ (hx t)⟩ = 1 from ht] at h'
    norm_num at h'
  have h2g : (Fintype.card (Fin g ⊕ Fin g) : ℤ) ≤ 2 * c :=
    FloerAnalysis.GenusDetection.card_le_two_mul_centre hD hσ hρ hne hC hν hu0 hv0 hu hv
      (R.lowIndex.symm.injective.comp (C.lo.injective.comp
        (Sum.inr_injective.comp Sum.inl_injective)))
      (R.highIndex.symm.injective.comp (C.hi.injective.comp
        (Sum.inr_injective.comp Sum.inl_injective)))
      (fun k => (C.back_saddle_mem R hφ k).2.1) (fun k => (C.back_saddle_mem R hφ k).2.2)
      hpA hpB hWA hWB hΩ hlower hupper hanti hkill
      (fun l hl' => R.exists_kernelMap C.isExteriorSide (C.isSection hφ)
        (C.isCompact_image_sheet hφ) C.mem_image_openSheet_iff
        (fun x hx => C.height_nonneg_of_mem_image_sheet hx) ((C.finite_sutures hφ).image R.back)
        _ (C.back_saddle_mem R hφ) (C.lowIndex_mem_range R hφ) (C.highIndex_mem_range R hφ)
        (C.eq_of_back_mem R hφ) (C.sign_pos_of_mem_closure_lower R hφ)
        (C.sign_neg_of_mem_closure_upper R hφ) (fun a x => (hud a).eq_neg_one_iff x) hsign p hp
        (C.exists_log_sheet R hφ (hX.sheet_isOfType hg) (by simp [two_mul]) p hp W hΩ)
        m w hU hdisp hlow hupp hloop l hl')
      hsymm
  simp at h2g
  linarith

end Centre

end KnotEnd

end Canon.Sutured

end
