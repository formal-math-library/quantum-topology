/-
Lemmas only: the groups of the levels are locally constant along a deformation.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BlockedCounts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.PushedSystem
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison

/-!
# Local independence of the parameter of a deformation

Along a deformation of a rigid marked diagram the paths of the data at parameters near a given one
pull back to tamed paths, and near a regular path at that parameter such pullbacks have its signed
counts in the classes that meet neither kind of points.  As on rigid diagrams the groups of the
levels depend neither on the path nor on the system of orientations, they are the same at nearby
parameters (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FarFloer.Signs.eventually_exists_pushed_counts`: paths and systems with the same counts.
* `FarFloer.Signs.eventually_hasSameLineGroups_diagramAt`: the groups are locally constant.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.BP FloerAnalysis.SymFamily
  FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S') (A₀ : AnalyticData D₀)
  {z : Finset D₀.Surface}

/-- **Paths with the same counts.**  Near a parameter some regular path has, for some system of
orientations, the signed counts of a regular path at that parameter on corresponding generators. -/
theorem eventually_exists_pushed_counts [Fact (1 ≤ (4 : ℝ≥0∞))] (hR : IsRigid D₀ z) (t₀ : ℝ)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hr : (F.diagramAt t₀).IsMinusRegular 4 J₀)
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) J}
      (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper))) :
    ∀ᶠ t in 𝓝 t₀, ∃ (K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
        (SymmetricProductSpace (F.At t) D₀.d))
      (o' : CoherentOrientation {J | (F.dataAt A₀ t).IsPath J}
        (torus (range ∘ (F.diagramAt t).lower)) (torus (range ∘ (F.diagramAt t).upper)))
      (e : (F.diagramAt t₀).Generator ≃ (F.diagramAt t).Generator),
      (F.dataAt A₀ t).IsPath K ∧ (F.diagramAt t).IsMinusRegular 4 K ∧
      (∀ L : (F.diagramAt t).Generator → ℤ, (F.diagramAt t).IsLevel (F.pointsAt z t) L ↔
        (F.diagramAt t₀).IsLevel (F.pointsAt z t₀) (L ∘ e)) ∧
      (∀ x y m, (F.diagramAt t).HasDegreeDifference (e x) (e y) m ↔
        (F.diagramAt t₀).HasDegreeDifference x y m) ∧
      ∀ x y, o'.signedCount K (e x) (e y)
          (IsBlockedClass (F.diagramAt t) (F.pointsAt z t) (e x) (e y)) =
        õ.signedCount J₀ x y (IsBlockedClass (F.diagramAt t₀) (F.pointsAt z t₀) x y) := by
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsm
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  have hRt : IsRigid (F.diagramAt t₀) (F.pointsAt z t₀) := isRigid_diagramAt F hR t₀
  obtain ⟨J', ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (F.dataAt A₀ t₀).exists_isNearlySymmetric
  have himage : ∀ a, Φ a '' (F.dataAt A₀ t₀).nearDiagonal =
      (F.dataAt A₀ (τ a)).nearDiagonal := fun a => by
    rw [F.nearDiagonal_dataAt_eq A₀ t₀ (τ a)]
    exact image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV
      (F.eqOn_compl_support hid a)
  have htamed := eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
    (F.diagramAt t₀).isCurveFamily_lower (F.diagramAt t₀).isCurveFamily_upper
    (F.diagramAt t₀).contMDiff_lower (F.diagramAt t₀).contMDiff_upper hVT
  have htamed' : ∀ᶠ a in 𝓝 t₀, ∀ K, (F.dataAt A₀ (τ a)).IsPath K →
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) (pullbackPath (Φ a) K) :=
    htamed.mono fun a ha K hK => ha K (by rw [himage a]; exact hK)
  -- the signed counts of the pullbacks persist
  have hcount := eventually_forall_finsum_diskSign_eq (F.dataAt A₀ t₀) hJ₀ hr.isHatRegular
    hRt.isAdmissible
    (fun x y => IsBlockedClass (F.diagramAt t₀) (F.pointsAt z t₀) x y)
    (fun x y φ h => h.isWFree_and_index)
    (l := F.nearbyPullbacks A₀ Φ J₀) (J := Prod.snd)
    (((F.tendsto_fst_nearbyPullbacks A₀).eventually htamed').and
      (F.eventually_exists_isPath_nearbyPullbacks A₀) |>.mono
        fun q ⟨hq, K, hK, hKq⟩ => hKq ▸ hq K hK)
    (F.tendsto_snd_nearbyPullbacks A₀)
    (F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid)
    (eventually_forall_ncard_eq_blocked F A₀ hWV hid hF hJ₀ two_lt_four four_ne_top
      hr.isHatRegular hRt)
  have h := F.eventually_exists_generic_pullback A₀ (τ := τ) (Φ := Φ) hW hWV hτ₀ hid hcont hbase
    h₀ hsm hJ₀
    (fun t K => (F.dataAt A₀ t).IsPath K ∧ (F.diagramAt t).IsMinusRegular 4 K)
    (fun t => (F.dataAt A₀ t).holdsForGenericPath_isMinusRegular two_lt_four four_ne_top)
    (Q := fun q => ∀ (x y : (F.diagramAt t₀).Generator) φ,
      IsBlockedClass (F.diagramAt t₀) (F.pointsAt z t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).Finite →
      (∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q (torus (range ∘ (F.diagramAt t₀).lower))
          (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ, õ.diskSign q φ O) =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ (F.diagramAt t₀).lower))
          (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ, õ.diskSign J₀ φ O)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩ õ)
  filter_upwards [h, htamed', Metric.ball_mem_nhds t₀ hε]
    with a ⟨K, hK, ⟨_, hKreg⟩, hQ, htori, hhom⟩ hta hab
  suffices hs : ∃ (K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
        (SymmetricProductSpace (F.At (τ a)) D₀.d))
      (o' : CoherentOrientation {J | (F.dataAt A₀ (τ a)).IsPath J}
        (torus (range ∘ (F.diagramAt (τ a)).lower)) (torus (range ∘ (F.diagramAt (τ a)).upper)))
      (e : (F.diagramAt t₀).Generator ≃ (F.diagramAt (τ a)).Generator),
      (F.dataAt A₀ (τ a)).IsPath K ∧ (F.diagramAt (τ a)).IsMinusRegular 4 K ∧
      (∀ L : (F.diagramAt (τ a)).Generator → ℤ,
        (F.diagramAt (τ a)).IsLevel (F.pointsAt z (τ a)) L ↔
          (F.diagramAt t₀).IsLevel (F.pointsAt z t₀) (L ∘ e)) ∧
      (∀ x y m, (F.diagramAt (τ a)).HasDegreeDifference (e x) (e y) m ↔
        (F.diagramAt t₀).HasDegreeDifference x y m) ∧
      ∀ x y, o'.signedCount K (e x) (e y)
          (IsBlockedClass (F.diagramAt (τ a)) (F.pointsAt z (τ a)) (e x) (e y)) =
        õ.signedCount J₀ x y (IsBlockedClass (F.diagramAt t₀) (F.pointsAt z t₀) x y) by
    rwa [hτ a hab] at hs
  set hm := F.identify t₀ (τ a)
  set hh := F.isOrientationPreservingOn_identify t₀ (τ a)
  have hl := fun s hs => htori s (Or.inl hs)
  have hu := fun s hs => htori s (Or.inr hs)
  obtain ⟨o', ho'⟩ := exists_pushed_system (D := F.diagramAt t₀) (h := hm) (hh := hh) hl hu
    hhom (F.pointsAt z t₀) õ
    (𝒥 := {J | (F.dataAt A₀ (τ a)).IsPath J}) (fun _ hJ => hJ.1) hta
  refine ⟨K, o', (F.diagramAt t₀).pushGenerator hm hh, hK, hKreg, fun L => ?_,
    (F.diagramAt t₀).hasDegreeDifference_pushforward_iff hm hh, fun x y => ?_⟩
  · rw [F.pointsAt_eq_map z t₀ (τ a)]
    exact (F.diagramAt t₀).isLevel_pushforward_iff hm hh (F.pointsAt z t₀) L
  rw [F.pointsAt_eq_map z t₀ (τ a)]
  refine (ho' K hK x y).trans (finsum_congr fun φ => ?_)
  split_ifs with hφ
  · -- finitely many orbits, as the path at the nearby parameter is regular
    exact hQ x y φ hφ (finite_unparametrizedModuli_pullbackPath (D := F.diagramAt t₀) (h := hm)
      (hh := hh) hl hu hhom (F.pointsAt z t₀) (fun x' y' ψ hψ =>
        (F.dataAt A₀ (τ a)).finite_unparametrizedModuli_of_isHatRegular two_lt_four four_ne_top hK
          hKreg.isHatRegular hψ.isWFree_and_index.1 hψ.isWFree_and_index.2) hφ)
  · rfl

/-- **Local independence of the parameter.**  Along a deformation of a rigid marked diagram the
diagrams at parameters near a given one have the groups of the levels of that one, in both
directions. -/
theorem eventually_hasSameLineGroups_diagramAt (hR : IsRigid D₀ z) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      HasSameLineGroups ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ ⟨F.diagramAt t, F.pointsAt z t⟩ ∧
        HasSameLineGroups ⟨F.diagramAt t, F.pointsAt z t⟩ ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  set A := F.dataAt A₀ t₀
  obtain ⟨J₀, hJ₀, hr₀⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4))
  obtain ⟨G, hG⟩ := exists_framedTori (F.diagramAt t₀).isCurveFamily_lower
    (F.diagramAt t₀).isCurveFamily_upper (F.diagramAt t₀).crosses
    (F.diagramAt t₀).contMDiff_lower (F.diagramAt t₀).contMDiff_upper
  obtain ⟨õ⟩ := nonempty_coherentOrientation hG
    (P := {J | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
      (torus (range ∘ (F.diagramAt t₀).upper)) J}) fun _ hJ => hJ
  filter_upwards [eventually_exists_pushed_counts F A₀ hR t₀ hJ₀ hr₀ õ] with t ht
  have hRt := isRigid_diagramAt F hR t₀
  have hRa := isRigid_diagramAt F hR t
  set P : MarkedDiagram := ⟨F.diagramAt t₀, F.pointsAt z t₀⟩
  set Q : MarkedDiagram := ⟨F.diagramAt t, F.pointsAt z t⟩
  set A' := F.dataAt A₀ t
  obtain ⟨K, o', e, hK, hKr, hlev, -, hcount⟩ := ht
  let o₀ : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
    (torus (range ∘ P.1.upper)) := restrictPaths õ fun _ hJ => isTamedPath_of_isPath hJ
  have hentries : ∀ x y, o'.signedCount K (e x) (e y) (IsBlockedClass Q.1 Q.2 (e x) (e y)) =
      o₀.signedCount J₀ x y (IsBlockedClass P.1 P.2 x y) := fun x y => by
    refine (hcount x y).trans ?_
    have hsign : ∀ φ O, o₀.diskSign (x := x) (y := y) J₀ φ O = õ.diskSign J₀ φ O := fun φ O =>
      diskSign_eq_of_sign_eq (o := õ) (o' := o₀) (isTamedPath_of_isPath hJ₀) hJ₀
        (fun _ _ _ _ => rfl) O
    simp only [CoherentOrientation.signedCount, hsign]
    rfl
  -- all regular paths and all systems of either diagram give the groups of `J₀` and of `K`
  have main : ∀ J J', A.IsPath J → P.1.IsMinusRegular 4 J → A'.IsPath J' →
      Q.1.IsMinusRegular 4 J' → ∀ (o : CoherentOrientation {K | A.IsPath K}
        (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper)))
        (o₁ : CoherentOrientation {K | A'.IsPath K}
          (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper)))
        (L : P.1.Generator → ℤ), P.1.IsLevel P.2 L → ∀ b,
          Nonempty (lineGroup P.1 P.2 o J L b ≃+ lineGroup Q.1 Q.2 o₁ J' (L ∘ e.symm) b) := by
    intro J J' hJ hJr hJ' hJ'r o o₁ L hL b
    have hL' : Q.1.IsLevel Q.2 (L ∘ e.symm) := (hlev _).2 (by
      rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp])
    have h₁ := nonempty_lineGroup_addEquiv_of_isRigid (P := P) hRt two_lt_four four_ne_top o
      hJ hJr.isHatRegular hJ₀ hr₀.isHatRegular hL b
    have h₂ := nonempty_lineGroup_addEquiv_system (P := P) hRt o o₀ J₀ hL b
    have h₃ := nonempty_lineGroup_addEquiv_of_entries (P := P) (Q := Q) (o := o₀) (o' := o')
      (J := J₀) (J' := K) hL hL' e (fun _ => 1) (κ := 0) (fun x => by simp)
      (fun x y => by simpa using hentries x y) b
    have h₄ := nonempty_lineGroup_addEquiv_system (P := Q) hRa o' o₁ K hL' b
    have h₅ := nonempty_lineGroup_addEquiv_of_isRigid (P := Q) hRa two_lt_four four_ne_top o₁
      hK hKr.isHatRegular hJ' hJ'r.isHatRegular hL' b
    rw [add_zero] at h₃
    exact ⟨(((h₁.some.trans h₂.some).trans h₃.some).trans h₄.some).trans h₅.some⟩
  have hP := hasSameLineGroups_self P hRt
  have hQ := hasSameLineGroups_self Q hRa
  have hgenA := A.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4)
  have hgenA' := A'.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4)
  refine ⟨hasSameLineGroups_of_generic_pair hP hQ A A' fun Good Good' hGood hGood' => ?_,
    hasSameLineGroups_of_generic_pair hQ hP A' A fun Good' Good hGood' hGood => ?_⟩
  all_goals
    obtain ⟨J, hJg, hJ, hJr⟩ :=
      Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hGood hgenA
    obtain ⟨J', hJ'g, hJ', hJ'r⟩ :=
      Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hGood' hgenA'
  · obtain ⟨o⟩ := nonempty_pointedOrientation A
    refine ⟨J, J', hJg, hJ'g, fun o₁ L' hL' => ⟨o, L' ∘ e, 0, (hlev L').1 hL', fun b => ?_⟩⟩
    have := main J J' hJ hJr hJ' hJ'r o o₁ (L' ∘ e) ((hlev L').1 hL') b
    rw [add_zero]
    rwa [show (L' ∘ e) ∘ e.symm = L' from funext fun x => by simp] at this
  · obtain ⟨o₁⟩ := nonempty_pointedOrientation A'
    refine ⟨J', J, hJ'g, hJg, fun o L hL => ⟨o₁, L ∘ e.symm, 0, (hlev _).2 (by
      rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]), fun b => ?_⟩⟩
    rw [add_zero]
    exact ⟨(main J J' hJ hJr hJ' hJ'r o o₁ L hL b).some.symm⟩

end FarFloer.Signs

end
