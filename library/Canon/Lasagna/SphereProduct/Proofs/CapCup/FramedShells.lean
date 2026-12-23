/-
Shells between framed links, read in the Khovanov homology of drawn links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lasagna.SphereProduct.Proofs.CapCup.MovedEnds
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# Shells between framed links

The clauses of `gl₂` Khovanov–Rozansky homology speak of links with the vertical framing.  A link
with another framing is moved by an isotopy of space to the vertical mirror of another record, and
the track of the isotopy acts by an isomorphism.  So the homology of the mirror of a drawn link,
with any framing, is read in the Khovanov homology of its diagram, and every shell acts, up to a
sign, by the map of its cobordism.

## Main definitions and results

* `Lasagna.IsFramedMirror`: the mirror image of a link of space, with any framing.
* `Lasagna.DrawnRecord.khMapSum`: the map of a cobordism in all degrees together.
* `Lasagna.Theory.IsKhRTwo.exists_readings`: the readings and the shells.
-/

open scoped CategoryTheory Manifold ContDiff DirectSum TensorProduct
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The framed link `L` of the sphere is the mirror image of the link `Y` of space, with any
framing. -/
def IsFramedMirror {n : ℕ} (L : SphereLink)
    (Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  L.tangents = GlTwo.RoundLink.tangents ⟨n, Y.mirror.toSphere⟩

/-- The vertical framing is one of them. -/
theorem IsVerticalMirror.isFramedMirror {n : ℕ} {L : SphereLink}
    {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsVerticalMirror L Y) :
    IsFramedMirror L Y :=
  h.1

/-- The mirrored motion of a compactly supported family of space. -/
theorem exists_isMirroredMotion {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : Manifold.IsSupportedFamily univ Θ) :
    ∃ (Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (θ : Knot.AmbientMotion), IsMirroredMotion Ψ θ ∧
      ∀ x, Ψ 1 (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x) := by
  obtain ⟨Ψ, hΨ, h0, -, hΨΘ⟩ := hΘ.exists_sphereFamily
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hm : ∀ x : EuclideanSpace ℝ (Fin 3), Knot.mirrorMap (Knot.mirrorMap x) = x := fun x => by
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply]
  have hs : ∀ {Υ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      Manifold.IsSupportedFamily univ Υ → ContDiff ℝ ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Knot.mirrorMap (Υ p.1 (Knot.mirrorMap p.2)) :=
    fun h => Knot.mirrorMap.contDiff.comp (h.1.comp
      (contDiff_fst.prodMk (Knot.mirrorMap.contDiff.comp contDiff_snd)))
  refine ⟨Ψ,
    { toFun := fun s x => Knot.mirrorMap (Θ s (Knot.mirrorMap x))
      invFun := fun s x => Knot.mirrorMap (Θ' s (Knot.mirrorMap x))
      contDiff_toFun := hs hΘ
      contDiff_invFun := hs hΘ'
      left_inv := fun s x => by rw [hm, (hinv s _).1, hm]
      right_inv := fun s x => by rw [hm, (hinv s _).2, hm]
      map_zero := fun x => by rw [hΘ.2.1, hm] }, ⟨hΨ, h0, fun s x => ?_⟩, hΨΘ 1⟩
  rw [hΨΘ]
  exact congrArg Knot.stereoInv (hm _).symm

/-- **A track to the record of another framing.** -/
theorem IsFramedMirror.exists_track {Y : DrawnRecord} {L : SphereLink}
    (hL : IsFramedMirror L Y.link) :
    ∃ (Y' : DrawnRecord) (L₁ : SphereLink) (Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (θ : Knot.AmbientMotion)
      (T : Knot.LinkCobordism Y.link Y'.link), IsVerticalMirror L₁ Y'.link ∧
      IsMirroredMotion Ψ θ ∧ L.IsMappedTo (Ψ 1) L₁ ∧ T.IsTrack ∧
      ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (θ.moveLink Y.link (endProfile ((1 + t) / 2))).carrier := by
  have hcar : L.carrier = Y.link.mirror.toSphere.carrier := by
    rw [OrientedFramedLink.carrier, hL]
    exact GlTwo.RoundLink.proj_image_tangents ⟨_, Y.link.mirror.toSphere⟩
  have hpole : Knot.spherePole ∉ L.carrier := by
    rw [hcar]
    intro h
    obtain ⟨i, t, e⟩ := mem_iUnion.1 h
    refine Knot.stereoInv_ne_pole (Y.link.mirror i t) ?_
    rw [← Knot.Link.toSphere_apply, e]
    simp [Knot.spherePole]
  obtain ⟨D, F, L₁, Θ, hD, hv, hΘ, hmap⟩ := exists_planeRecord_of_notMem hpole
  obtain ⟨Ψ, θ, h, h1⟩ := exists_isMirroredMotion hΘ
  have hL₁ := hmap (Ψ 1) h1
  obtain ⟨e, φ, hφ⟩ : GlTwo.RoundLink.IsImage (Ψ 1) ⟨_, Y.link.mirror.toSphere⟩
      ⟨_, F.link.mirror.toSphere⟩ := by
    refine GlTwo.RoundLink.isImage_of_tangents (fun v hv' => ?_) ?_
    · have := mem_image_of_mem (tangentMap (𝓡 3) (𝓡 3) (Ψ 1)) (hL.symm.subset hv')
      rw [hL₁.1, hv.1] at this
      exact this
    · rw [← GlTwo.RoundLink.proj_image_tangents, ← hcar,
        ← OrientedFramedLink.carrier_eq_image hL₁, OrientedFramedLink.carrier, hv.1]
      exact subset_rfl
  have hend : ∀ i t, θ.toFun 1 (Y.link i t) = F.link (e i) (φ i t) := fun i t => by
    refine Knot.mirrorMap.injective (Knot.stereoInv_injective ?_)
    have e' := (hφ i).2.2.2 t
    dsimp only at e'
    rw [Knot.Link.toSphere_apply, Knot.Link.toSphere_apply] at e'
    rw [← h.apply_stereoInv]
    exact e'
  obtain ⟨ε, hε, hzero⟩ := exists_endProfile_eq_zero
  obtain ⟨ε', hε', hone⟩ := exists_endProfile_eq_one
  obtain ⟨T, hT, hTc⟩ := θ.exists_isTrack (Y := Y.link) (Y' := F.link)
    ⟨e, φ, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, hend i⟩⟩
    (β := fun t => endProfile ((1 + t) / 2))
    (contDiff_endProfile.comp ((contDiff_const.add contDiff_id).div_const 2))
    ⟨2 * ε, by linarith, fun t ht => hzero _ (by linarith)⟩
    ⟨2 * ε', by linarith, fun t ht => hone _ (by linarith)⟩
  exact ⟨⟨D, F, hD⟩, L₁, Ψ, θ, T, hv, h, hL₁, hT, hTc⟩

namespace DrawnRecord

variable (so : StateOrders) (k : Type) [CommRing k] {X Y Z : DrawnRecord}

/-- The map of a cobordism on the homology over `k`, all degrees together. -/
def khMapSum (S : Knot.LinkCobordism X.link Y.link) :
    (⨁ h, k ⊗[ℤ] khTotal so X.diagram h) →ₗ[k] ⨁ h, k ⊗[ℤ] khTotal so Y.diagram h :=
  DirectSum.lmap fun h => (khMap so X Y S h).hom.baseChange k

variable {k} in
/-- A multiple of a family of maps is one on all degrees together. -/
theorem lmap_baseChange_eq_smul {M N : ℤ → ModuleCat.{0} ℤ} {f g : ∀ h, M h ⟶ N h} {n : ℤ}
    (hf : ∀ h, f h = n • g h) (x : ⨁ h, k ⊗[ℤ] M h) :
    DirectSum.lmap (fun h => (f h).hom.baseChange k) x =
      (n : k) • DirectSum.lmap (fun h => (g h).hom.baseChange k) x := by
  obtain rfl := funext hf
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | of h x =>
    rw [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, DirectSum.lmap_lof, ← map_smul]
    exact congrArg _ ((LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
      (fun f : M h →ₗ[ℤ] N h => f.baseChange k) LinearMap.baseChange_add) n (g h).hom) x).trans
        (Int.cast_smul_eq_zsmul k _ _).symm)

/-- A stack has the composite up to a sign. -/
theorem exists_sign_khMapSum_stack (S : Knot.LinkCobordism X.link Y.link)
    (T : Knot.LinkCobordism Y.link Z.link) : ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ x,
      khMapSum so k (X := X) (Y := Z) (S.stack T) x =
        s • khMapSum so k T (khMapSum so k S x) := by
  obtain ⟨ε, hε⟩ := exists_sign_khMap_of_stack so (X := X) (Z := Z) (.refl (S.stack T))
  refine ⟨((ε : ℤ) : k), by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp, fun x =>
    (lmap_baseChange_eq_smul hε x).trans (congrArg (((ε : ℤ) : k) • ·) ?_)⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | of h x =>
    rw [← DirectSum.lof_eq_of k, khMapSum, khMapSum, DirectSum.lmap_lof, DirectSum.lmap_lof,
      DirectSum.lmap_lof, ModuleCat.hom_comp, LinearMap.baseChange_comp]
    rfl

/-- Cobordisms that are inverse to each other have inverse maps up to a sign. -/
theorem exists_sign_khMapSum_khMapSum {S : Knot.LinkCobordism X.link Y.link}
    {T : Knot.LinkCobordism Y.link X.link}
    (h : (Knot.LinkCobordism.cylinder X.link).IsotopicB (S.stack T)) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ x, khMapSum so k T (khMapSum so k S x) = s • x := by
  obtain ⟨ε, hε⟩ := exists_sign_khMap_of_cylinder so h
  obtain ⟨s, hs, hST⟩ := exists_sign_khMapSum_stack so k (X := X) (Z := X) S T
  refine ⟨s * ((ε : ℤ) : k), ?_, fun x => ?_⟩
  · rcases hs with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hid : DirectSum.lmap (fun h => (𝟙 (khTotal so X.diagram h) :
      khTotal so X.diagram h ⟶ _).hom.baseChange k) = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun h => LinearMap.ext fun y => ?_
    rw [LinearMap.comp_apply, DirectSum.lmap_lof, ModuleCat.hom_id, LinearMap.baseChange_id]
    rfl
  have e := (hST x).symm.trans (lmap_baseChange_eq_smul hε x)
  rw [hid] at e
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  rw [mul_smul, ← LinearMap.id_apply (R := k) x, ← e, smul_smul, hss, one_smul, LinearMap.id_apply]

/-- **A track acts by an isomorphism.** -/
def trackEquiv {T : Knot.LinkCobordism X.link Y.link} (hT : T.IsTrack) :
    (⨁ h, k ⊗[ℤ] khTotal so X.diagram h) ≃ₗ[k] ⨁ h, k ⊗[ℤ] khTotal so Y.diagram h :=
  LinearEquiv.ofBijective (khMapSum so k T) (by
    obtain ⟨_, f, hf⟩ := hT
    obtain ⟨s, hs, h₁⟩ := exists_sign_khMapSum_khMapSum so k
      (FloerLinks.Ball.isotopicB_stack_reverse hf)
    obtain ⟨t, ht, h₂⟩ := exists_sign_khMapSum_khMapSum so k
      (FloerLinks.Ball.isotopicB_reverse_stack hf)
    refine ⟨fun x y h => ?_, fun y => ⟨t • khMapSum so k T.reverse y, ?_⟩⟩
    · have e := congrArg (s • ·) ((h₁ x).symm.trans ((congrArg _ h).trans (h₁ y)))
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
      simpa only [smul_smul, hss, one_smul] using e
    · have htt : t * t = 1 := by rcases ht with rfl | rfl <;> simp
      rw [map_smul, h₂, smul_smul, htt, one_smul])

end DrawnRecord

/-- A family of modules indexed by pairs whose members are the parts of modules indexed by the
first entries has the sum of these modules. -/
theorem exists_sumEquiv {k : Type*} [CommRing k] {V : ℤ × ℤ → Type*} [∀ p, AddCommGroup (V p)]
    [∀ p, Module k (V p)] {W : ℤ → Type*} [∀ h, AddCommGroup (W h)] [∀ h, Module k (W h)]
    {P : ∀ h : ℤ, ℤ → Submodule k (W h)} (e : ∀ h q, V (h, q) ≃ₗ[k] P h q)
    (hP : ∀ h, DirectSum.IsInternal (P h)) :
    ∃ κ : (⨁ p, V p) ≃ₗ[k] ⨁ h, W h,
      ∀ h q v, κ (DirectSum.of V (h, q) v) = DirectSum.lof k ℤ W h (e h q v).val := by
  let f : (⨁ p, V p) →ₗ[k] ⨁ h, W h := DirectSum.toModule k _ _ fun p =>
    DirectSum.lof k ℤ W p.1 ∘ₗ (P p.1 p.2).subtype ∘ₗ (e p.1 p.2).toLinearMap
  have hf : ∀ h q v, f (DirectSum.of V (h, q) v) = DirectSum.lof k ℤ W h (e h q v).val :=
    fun h q v => DirectSum.toModule_lof k (h, q) v
  -- the inverse
  let d : ∀ h, (⨁ q, P h q) ≃ₗ[k] W h := fun h =>
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (P h)) (hP h)
  have hd : ∀ h q (y : P h q), d h (DirectSum.lof k ℤ (fun q => P h q) q y) = y.val :=
    fun h q y => DirectSum.coeLinearMap_lof _ q y
  let g : (⨁ h, W h) →ₗ[k] ⨁ p, V p := DirectSum.toModule k _ _ fun h =>
    (DirectSum.toModule k ℤ (⨁ p, V p) fun q =>
      DirectSum.lof k _ V (h, q) ∘ₗ (e h q).symm.toLinearMap) ∘ₗ (d h).symm.toLinearMap
  have hg : ∀ h q (y : P h q), g (DirectSum.lof k ℤ W h y.val) =
      DirectSum.lof k _ V (h, q) ((e h q).symm y) := fun h q y => by
    rw [DirectSum.toModule_lof, ← hd]
    show DirectSum.toModule k ℤ _ _ ((d h).symm (d h _)) = _
    rw [LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]
    rfl
  have hgf : g ∘ₗ f = LinearMap.id := DirectSum.linearMap_ext k fun ⟨h, q⟩ =>
    LinearMap.ext fun v => by
      show g (f (DirectSum.of V (h, q) v)) = DirectSum.lof k _ V (h, q) v
      rw [hf, hg, LinearEquiv.symm_apply_apply]
  have hfg : f ∘ₗ g = LinearMap.id := DirectSum.linearMap_ext k fun h => by
    suffices key : (f ∘ₗ g) ∘ₗ DirectSum.lof k ℤ W h ∘ₗ (d h).toLinearMap =
        DirectSum.lof k ℤ W h ∘ₗ (d h).toLinearMap from
      LinearMap.ext fun w => by
        simpa using LinearMap.congr_fun key ((d h).symm w)
    refine DirectSum.linearMap_ext k fun q => LinearMap.ext fun y => ?_
    show f (g (DirectSum.lof k ℤ W h (d h (DirectSum.lof k ℤ (fun q => P h q) q y)))) =
      DirectSum.lof k ℤ W h (d h (DirectSum.lof k ℤ (fun q => P h q) q y))
    rw [hd, hg]
    exact (hf h q _).trans (by rw [LinearEquiv.apply_symm_apply])
  exact ⟨LinearEquiv.ofLinearMap f g hfg hgf, hf⟩

namespace Theory

variable {k : Type} [Field k] [Module.Flat ℤ k] {A : Theory.{0} k 2}

/-- The parts of the renormalised degrees give the whole. -/
theorem isInternal_khRTwoPart (so : StateOrders) (k : Type) [Field k]
    (D : BarNatan.OrientedTangleDiagram []) (r : ℤ) :
    DirectSum.IsInternal (M := k ⊗[ℤ] khTotal so D r) (S := Submodule k (k ⊗[ℤ] khTotal so D r))
      fun q => (khRTwoPart so D (r, q)).baseChange k := by
  have h := GlTwo.isInternal_khPart_baseChange so k D r
  let e : ℤ ≃ ℤ :=
    { toFun := fun q => -q - ((D.numNegative : ℤ) - D.numPositive)
      invFun := fun q => -q - ((D.numNegative : ℤ) - D.numPositive)
      left_inv := fun q => by ring
      right_inv := fun q => by ring }
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.submodule_iSupIndep.comp e.injective)
    ((e.iSup_comp (g := fun j => (khPart so D r j).baseChange k)).trans h.submodule_iSup_eq_top)

/-- The map of a shell between vertical mirrors, read in the homologies of the records. -/
theorem IsKhRTwo.exists_verticalReadings (hA : A.IsKhRTwo) (so : StateOrders) :
    ∃ κ : ∀ (X : DrawnRecord) (K : SphereLink), IsVerticalMirror K X.link →
        ((⨁ p, A.space K p) ≃ₗ[k] ⨁ h, k ⊗[ℤ] khTotal so X.diagram h),
      ∀ (X Y : DrawnRecord) (K L : SphereLink) (hK : IsVerticalMirror K X.link)
        (hL : IsVerticalMirror L Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (E : Diagram (fun _ : Unit => K) L), E.IsShellOf S → ∃ s : k, (s = 1 ∨ s = -1) ∧
          ∀ v, κ Y L hL (A.totalMap E v) = s • DrawnRecord.khMapSum so k S (κ X K hK v) := by
  obtain ⟨e, he⟩ := hA.shellLaw so
  choose κ hκ using fun (X : DrawnRecord) (K : SphereLink) (hK : IsVerticalMirror K X.link) =>
    exists_sumEquiv (V := fun p => A.space K p) (W := fun h => k ⊗[ℤ] khTotal so X.diagram h)
      (P := fun h q => (khRTwoPart so X.diagram (h, q)).baseChange k)
      (fun h q => e X.diagram X.frame X.shows' K hK (h, q)) (isInternal_khRTwoPart so k X.diagram)
  refine ⟨κ, fun X Y K L hK hL S E hE => ?_⟩
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_khMap so hm (.refl S)
  obtain ⟨s, hs, hsE⟩ := he _ _ _ _ X.shows' Y.shows' K L hK hL S S m J E hJ hm (.refl _) hE
  have hv : ∀ v, κ Y L hL (A.totalMap E v) = s • DirectSum.lmap
      (fun h => (m.homologyMap khFunctor so h).hom.baseChange k) (κ X K hK v) := fun v => by
    suffices h : (κ Y L hL).toLinearMap ∘ₗ A.totalMap E = s • (DirectSum.lmap
        (fun h => (m.homologyMap khFunctor so h).hom.baseChange k) ∘ₗ (κ X K hK).toLinearMap) from
      LinearMap.congr_fun h v
    refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      DirectSum.lof_eq_of, Theory.totalMap_of]
    refine (hκ Y L hL _ _ _).trans ((hsE p x).trans ?_)
    rw [show κ X K hK (DirectSum.of (fun q => A.space K q) p x) = _ from hκ X K hK p.1 p.2 x,
      DirectSum.lmap_lof]
  refine ⟨s * ((ε : ℤ) : k), ?_, fun v => ?_⟩
  · rcases hs with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · have hεε : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [hv, DrawnRecord.khMapSum, DrawnRecord.lmap_baseChange_eq_smul hε, smul_smul, mul_assoc, hεε,
      mul_one]

/-- **Shells between links with any framings**, read in the homologies of the records. -/
theorem IsKhRTwo.exists_readings (hA : A.IsKhRTwo) (so : StateOrders) :
    ∃ κ : ∀ (X : DrawnRecord) (K : SphereLink), IsFramedMirror K X.link →
        ((⨁ p, A.space K p) ≃ₗ[k] ⨁ h, k ⊗[ℤ] khTotal so X.diagram h),
      ∀ (X Y : DrawnRecord) (K L : SphereLink) (hK : IsFramedMirror K X.link)
        (hL : IsFramedMirror L Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (E : Diagram (fun _ : Unit => K) L), E.IsShellOf S → ∃ s : k, (s = 1 ∨ s = -1) ∧
          ∀ v, κ Y L hL (A.totalMap E v) = s • DrawnRecord.khMapSum so k S (κ X K hK v) := by
  obtain ⟨μ, hμ⟩ := hA.exists_verticalReadings so
  choose Z M Ψ θ T hM hΨ hmap hT hTc using
    fun (X : DrawnRecord) (K : SphereLink) (hK : IsFramedMirror K X.link) => hK.exists_track
  let τ := fun X K hK => A.transportSum (Ψ X K hK 1) (hΨ X K hK).preserves K (M X K hK)
    (hmap X K hK)
  refine ⟨fun X K hK => (τ X K hK).trans ((μ _ _ (hM X K hK)).trans
    (DrawnRecord.trackEquiv so k (hT X K hK)).symm), fun X Y K L hK hL S E hE => ?_⟩
  obtain ⟨E₁, hE₁, e₁⟩ := hE.exists_stack_track A (hΨ Y L hL) (hTc Y L hL) (hmap Y L hL)
  obtain ⟨E₂, hE₂, e₂⟩ := hE₁.exists_track_stack A (hΨ X K hK) (hTc X K hK) (hmap X K hK)
  obtain ⟨s, hs, h⟩ := hμ _ _ _ _ (hM X K hK) (hM Y L hL) _ E₂ hE₂
  obtain ⟨_, f, hf⟩ := hT X K hK
  obtain ⟨s₁, hs₁, h₁⟩ := DrawnRecord.exists_sign_khMapSum_khMapSum so k
    (FloerLinks.Ball.isotopicB_stack_reverse hf)
  obtain ⟨s₂, hs₂, h₂⟩ := DrawnRecord.exists_sign_khMapSum_stack so k (Z := Z Y L hL) S (T Y L hL)
  obtain ⟨s₃, hs₃, h₃⟩ := DrawnRecord.exists_sign_khMapSum_stack so k (Z := Z Y L hL)
    (T X K hK).reverse (S.stack (T Y L hL))
  refine ⟨s * s₃ * s₁ * s₂, ?_, fun v => ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      rcases hs₃ with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ := (DrawnRecord.trackEquiv so k (hT X K hK)).surjective
    (μ _ _ (hM X K hK) (τ X K hK v))
  have key := h (τ X K hK v)
  rw [e₂, e₁, ← hu, h₃] at key
  have h₁' : DrawnRecord.khMapSum so k (T X K hK).reverse
      (DrawnRecord.trackEquiv so k (hT X K hK) u) = s₁ • u := h₁ u
  rw [h₁', map_smul, h₂, smul_smul, smul_smul, smul_smul] at key
  show (DrawnRecord.trackEquiv so k (hT Y L hL)).symm
    (μ _ _ (hM Y L hL) (τ Y L hL (A.totalMap E v))) =
      _ • DrawnRecord.khMapSum so k S ((DrawnRecord.trackEquiv so k (hT X K hK)).symm
        (μ _ _ (hM X K hK) (τ X K hK v)))
  rw [← hu, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, map_smul]
  exact key

end Theory

end Lasagna

end
