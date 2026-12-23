/-
The state space of the standard handlebody of genus one as the space of the Clifford torus.
-/
import Canon.Lemmas.Export.TQFT.StandardTorusShrink
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.WRT.CliffordShear

/-!
# The state space of the standard handlebody of genus one

The map `Export.StandardTorus.toSphere` takes the first solid torus of the 3-sphere from the
standard handlebody of genus one and the outside of the handlebody into the second solid torus.  It
identifies the state space of the handlebody with the space of the splitting of the 3-sphere along
the Clifford torus, over every ring and at every parameter.

## Main results

* `Export.StandardTorus.map_pairing`: the pairing with a link outside the handlebody is that of the
  splitting.
* `Export.StandardTorus.stateSpaceEquiv`: the identification of the two spaces.
* `Export.StandardTorus.stateSpaceEquiv_ofLink`: its values on links.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export.StandardTorus

open WRT WRT.Clifford

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {e : ℝ} (he : e ^ 2 = 1)

/-- Where the first complex coordinate does not vanish the vector is off the half plane that is
left out. -/
theorem lt_root {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < normSq₁ x) : x 3 < root x := by
  refine (le_abs_self _).trans_lt ((Real.sqrt_sq_eq_abs (x 3)).symm.trans_lt ?_)
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have : 0 < x 0 ^ 2 + x 1 ^ 2 := hx
  linarith

/-- The points of the first solid torus come from the handlebody. -/
theorem toSpace_mem (he : e ^ 2 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ lower) : toSpace e x ∈ standardHandlebodies [1] := by
  have h0 : 0 < normSq₁ (x : EuclideanSpace ℝ (Fin 4)) :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt (show normSq₂ _ < normSq₁ _ from hx)
  by_contra h
  have h1 := toSphere_mem_upper he h
  rw [toSphere_toSpace he (lt_root h0)] at h1
  exact Set.disjoint_left.1 disjoint_lower_upper hx h1

variable {s : HeegaardSplitting Surface.torusOrientation 1} (hl : s.lower = lower)
  (hb : s.bicollar = bicollar)

/-- The map of the first solid torus into the handlebody. -/
def toHandlebody (he : e ^ 2 = 1) (hl : s.lower = lower) (x : s.lower) : standardHandlebodies [1] :=
  ⟨toSpace e (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), toSpace_mem he (hl ▸ x.2)⟩

/-- The map to the sphere undoes it. -/
theorem toSphere_toHandlebody (x : s.lower) : toSphere e (toHandlebody he hl x) = x := by
  have hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ lower := hl ▸ x.2
  exact toSphere_toSpace he (lt_root ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt
    (show normSq₂ _ < normSq₁ _ from hx)))

/-- The map of the first solid torus into the handlebody is smooth. -/
theorem contMDiff_toHandlebody : ContMDiff (𝓡 3) (𝓡 3) ∞ (toHandlebody he hl) := by
  rw [Manifold.contMDiff_opens_iff]
  intro x
  have hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ lower := hl ▸ x.2
  exact ((contDiffAt_toSpace e (lt_root ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt
    (show normSq₂ _ < normSq₁ _ from hx)))).contMDiffAt.comp _ (contMDiff_coe_sphere _)).comp x
      contMDiff_subtype_val.contMDiffAt

/-- The map of the first solid torus into the handlebody is injective. -/
theorem injective_toHandlebody : Injective (toHandlebody he hl) := fun x y h => Subtype.ext (by
  rw [← toSphere_toHandlebody he hl x, h, toSphere_toHandlebody])

/-- At large heights the second coordinate dominates. -/
theorem mul_one_sub_weight_le {t : ℝ} (ht : 9 ≤ t) : 260 * (1 - weight t) ≤ weight t := by
  have h9 : 260 / 261 ≤ weight 9 := by
    have h : √(1 + 9 ^ 2 : ℝ) ≤ 2349 / 259 := Real.sqrt_le_iff.2 (by norm_num)
    have h0 := sqrt_one_add_sq_pos 9
    have : 259 / 261 ≤ 9 / √(1 + 9 ^ 2 : ℝ) := by
      rw [le_div_iff₀ h0]
      linarith
    unfold weight
    linarith
  linarith [strictMono_weight.monotone ht]

/-- The collar of the second solid torus moved up by `9 u²`. -/
def raise (s : HeegaardSplitting Surface.torusOrientation 1) (u : ℝ) (q : (Circle × Circle) × ℝ) :
    s.upper :=
  ⟨s.bicollar (q.1, upperCollar q.2 + 9 * u ^ 2),
    s.mem_upper _ _ (add_pos_of_pos_of_nonneg (upperCollar_pos _) (by positivity))⟩

/-- The moved collar is smooth in the time and the point. -/
theorem contMDiff_raise : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
    fun p : ℝ × ((Circle × Circle) × ℝ) => raise s p.1 p.2 := by
  rw [Manifold.contMDiff_opens_iff]
  refine s.isLocalDiffeomorph.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk ?_)
  exact (isReparam_upperCollar.1.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)).add
    ((contDiff_const.mul (contDiff_id.pow 2)).contMDiff.comp contMDiff_fst)

/-- The height change of the moved collar is a reparametrisation. -/
theorem isReparam_raise (u : ℝ) : IsReparam fun t => upperCollar t + 9 * u ^ 2 :=
  ⟨isReparam_upperCollar.1.add contDiff_const, fun t => by
    rw [deriv_add_const]
    exact isReparam_upperCollar.2 t⟩

/-- The moved collar is injective. -/
theorem injective_raise (u : ℝ) : Injective (raise s u) :=
  injective_of_coe_eq (fun _ => rfl)
    (Manifold.injective_bicollar_comp s.injective (isReparam_raise u).strictMono.injective)

/-- The moved collar preserves orientation. -/
theorem preserves_raise (u : ℝ) :
    (thickenedOrientation Surface.torusOrientation).Preserves s.upperOrientation (raise s u) :=
  preserves_of_coe_eq s.preserves_upper (fun _ => rfl)
    (contMDiff_bicollar_comp s.isLocalDiffeomorph.contMDiff (isReparam_raise u).1)
    (preserves_bicollar_comp s.isLocalDiffeomorph s.preserves (isReparam_raise u))

variable (ho : (Manifold.Orientation.euclidean 3).Preserves s.orientation (toSphere e))

include he ho

/-- The map of the handlebody to the sphere preserves orientation. -/
theorem preserves_toSphere_val : (standardHandlebodiesOrientation [1]).Preserves s.orientation
    (toSphere e ∘ Subtype.val) := fun p =>
  (ho p).comp ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ p)
    ((contMDiff_toSphere he).mdifferentiable (by simp) _)
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)

/-- The map of the first solid torus into the handlebody preserves orientation. -/
theorem preserves_toHandlebody :
    s.lowerOrientation.Preserves (standardHandlebodiesOrientation [1]) (toHandlebody he hl) := by
  intro x
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSphere e ∘ Subtype.val)
    (preserves_toSphere_val he ho _) ?_
    (((contMDiff_toSphere he).comp contMDiff_subtype_val).mdifferentiable (by simp) _)
    ((contMDiff_toHandlebody he hl).mdifferentiable (by simp) _)
  have h : (toSphere e ∘ Subtype.val) ∘ toHandlebody he hl = Subtype.val :=
    funext (toSphere_toHandlebody he hl)
  rw [h]
  exact s.preserves_lower x

/-- The shrunk handlebody in the first solid torus. -/
def coreMap (he : e ^ 2 = 1) (hl : s.lower = lower) (p : standardHandlebodies [1]) : s.lower :=
  ⟨toSphere e (shrinkHandlebody 1 p), hl.symm ▸ (show normSq₂ _ < normSq₁ _ by
    linarith [normSq₂_toSphere_shrinkHandlebody he p])⟩

omit ho in
/-- Back in the handlebody it is the shrunk handlebody. -/
theorem toHandlebody_comp_coreMap : toHandlebody he hl ∘ coreMap he hl = shrinkHandlebody 1 :=
  funext fun _ => Subtype.ext (toSpace_toSphere he _)

omit ho in
/-- The map of the handlebody to the first solid torus is smooth. -/
theorem contMDiff_coreMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (coreMap he hl) := by
  have h := (contMDiff_toSphere he).comp (contMDiff_subtype_val.comp
    (contMDiff_shrinkHandlebody_apply 1))
  exact contMDiff_of_coe_eq (fun _ => rfl) h

omit ho in
/-- The map of the handlebody to the first solid torus is injective. -/
theorem injective_coreMap : Injective (coreMap he hl) :=
  Injective.of_comp (f := toHandlebody he hl) (by
    rw [toHandlebody_comp_coreMap]
    exact injective_shrinkHandlebody _)

/-- The map of the handlebody to the first solid torus preserves orientation. -/
theorem preserves_coreMap : (standardHandlebodiesOrientation [1]).Preserves s.lowerOrientation
    (coreMap he hl) := by
  have hs := contMDiff_shrinkHandlebody_apply 1
  have hv := (contMDiff_toSphere he).comp (contMDiff_subtype_val (n := ∞)
    (U := standardHandlebodies [1]))
  exact preserves_of_coe_eq s.preserves_lower (fun _ => rfl) (hv.comp hs) fun p =>
    (preserves_toSphere_val he ho _).comp (preserves_shrinkHandlebody _ p)
      (hv.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)

/-! ### The pairings -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The map to the sphere is injective on skeins: both skein modules are free on the empty link. -/
theorem injective_map_toSphere : Injective
    (SkeinModule.map (Manifold.Orientation.euclidean 3) s.orientation R A (toSphere e)) := by
  obtain ⟨f, -, -, hf, -⟩ := SkeinModule.exists_linearEquiv_sphere s.orientation A
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨b, rfl⟩ : ∃ b : R, b • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ = y := by
    refine ⟨SkeinModule.bracketEquiv A y, (SkeinModule.bracketEquiv A).injective ?_⟩
    rw [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one]
  have h := congrArg f hy
  rw [map_smul, map_smul, SkeinModule.map_mk (contMDiff_toSphere he) (injective_toSphere he) ho,
    FramedLink.map_empty, hf, map_zero, smul_eq_mul, mul_one] at h
  rw [h, zero_smul]

/-- The pairing of the handlebody with an outside link is the pairing of the splitting. -/
theorem map_pairing {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hV : Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3)))) {W : FramedLink (𝓡 3) s.upper}
    (hW : Subtype.val '' (W : Set s.upper) = toSphere e '' (V : Set (EuclideanSpace ℝ (Fin 3))))
    (u : SkeinModule s.lowerOrientation R A) :
    SkeinModule.map (Manifold.Orientation.euclidean 3) s.orientation R A (toSphere e)
        (StandardStateSpace.pairing [1] R A V hV (SkeinModule.map s.lowerOrientation
          (standardHandlebodiesOrientation [1]) R A (toHandlebody he hl) u)) =
      BHMVSpace.hopfPairing s R A u (SkeinModule.mk s.upperOrientation R A W) := by
  refine LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := (SkeinModule.map (Manifold.Orientation.euclidean 3) s.orientation R A (toSphere e)).comp
      ((StandardStateSpace.pairing [1] R A V hV).comp (SkeinModule.map s.lowerOrientation
        (standardHandlebodiesOrientation [1]) R A (toHandlebody he hl))))
    (g' := (BHMVSpace.hopfPairing s R A).flip (SkeinModule.mk s.upperOrientation R A W))
    fun L => ?_) u
  have hm := FramedLink.coe_map (contMDiff_toHandlebody he hl) (injective_toHandlebody he hl)
    (preserves_toHandlebody he hl ho) L
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [SkeinModule.map_mk (contMDiff_toHandlebody he hl) (injective_toHandlebody he hl)
    (preserves_toHandlebody he hl ho), StandardStateSpace.pairing_mk,
    SkeinModule.map_mk (contMDiff_toSphere he) (injective_toSphere he) ho]
  refine (s.isUnionPairing_hopfPairing R A L W _ ?_).symm
  rw [FramedLink.coe_map (contMDiff_toSphere he) (injective_toSphere he) ho,
    StandardStateSpace.coe_linkWith rfl, image_union, hW, hm, image_image, image_image]
  simp only [toSphere_toHandlebody]

include hb

/-- The skeins of the kernel of the splitting go into the radical. -/
theorem map_mem_radical {u : SkeinModule s.lowerOrientation R A}
    (hu : u ∈ BHMVSpace.kernel s R A) :
    SkeinModule.map s.lowerOrientation (standardHandlebodiesOrientation [1]) R A
      (toHandlebody he hl) u ∈ StandardStateSpace.radical [1] R A := by
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker]
  intro V hV
  have hm := FramedLink.coe_map (contMDiff_toSphere he) (injective_toSphere he) ho V
  obtain ⟨W, hW⟩ := (V.map (toSphere e)).exists_opens (U := s.upper) (by
    rw [hm]
    rintro _ ⟨p, hp, rfl⟩
    rw [upper_eq s hl hb]
    exact toSphere_mem_upper he fun h => Set.disjoint_left.1 hV h hp)
  refine injective_map_toSphere he ho R A ?_
  rw [map_pairing he hl ho R A hV (hW.trans hm), map_zero, LinearMap.mem_ker.1 hu,
    LinearMap.zero_apply]

/-- A skein that goes into the radical is in the kernel of the splitting: every skein of the second
solid torus comes from near its core, which is outside the handlebody. -/
theorem mem_kernel_of_map_mem_radical {u : SkeinModule s.lowerOrientation R A}
    (hu : SkeinModule.map s.lowerOrientation (standardHandlebodiesOrientation [1]) R A
      (toHandlebody he hl) u ∈ StandardStateSpace.radical [1] R A) :
    u ∈ BHMVSpace.kernel s R A := by
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker] at hu
  refine LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_)
  have hr : ∀ w, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (raise s w) := fun w =>
    contMDiff_raise.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨x, rfl⟩ := surjective_map_upperCollar (R := R) (upper_eq s hl hb) (hr 0)
    (injective_raise 0) (preserves_raise 0) (fun q => by
      show s.bicollar (q.1, upperCollar q.2 + 9 * 0 ^ 2) = _
      rw [hb, zero_pow two_ne_zero, mul_zero, add_zero]) A v
  rw [SkeinModule.map_eq_of_family (G := raise s) contMDiff_raise (fun w _ => injective_raise w)
    fun w _ => preserves_raise w]
  have hn : ∀ q, normSq₁ ((raise s 1 q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = 1 - weight (upperCollar q.2 + 9 * 1 ^ 2) ∧
      normSq₂ ((raise s 1 q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = weight (upperCollar q.2 + 9 * 1 ^ 2) := fun q => by
    show normSq₁ (s.bicollar _ : EuclideanSpace ℝ (Fin 4)) = _ ∧
      normSq₂ (s.bicollar _ : EuclideanSpace ℝ (Fin 4)) = _
    rw [hb]
    exact ⟨normSq₁_bicollar _, normSq₂_bicollar _⟩
  have h0 : ∀ q, 0 < normSq₁ ((raise s 1 q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) := fun q => by
    rw [(hn q).1]
    linarith [weight_lt_one (upperCollar q.2 + 9 * 1 ^ 2)]
  set k : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    toSpace e (raise s 1 q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hk : ∀ q, toSphere e (k q) = raise s 1 q := fun q => toSphere_toSpace he (lt_root (h0 q))
  have hks : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k := fun q =>
    ContMDiffAt.comp q (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toSpace e y)
      ((contDiffAt_toSpace e (lt_root (h0 q))).contMDiffAt.comp _ (contMDiff_coe_sphere _))
      (contMDiff_subtype_val.comp (hr 1)).contMDiffAt
  have hki : Injective k := fun q q' h => injective_raise 1 (Subtype.ext (by rw [← hk, h, hk]))
  have hko : (thickenedOrientation Surface.torusOrientation).Preserves
      (Manifold.Orientation.euclidean 3) k := fun q => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSphere e) (ho _) ?_
      ((contMDiff_toSphere he).mdifferentiable (by simp) _) (hks.mdifferentiable (by simp) _)
    rw [show toSphere e ∘ k = Subtype.val ∘ raise s 1 from funext hk]
    exact (s.preserves_upper _).comp (preserves_raise 1 q)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
      ((hr 1).mdifferentiable (by simp) _)
  refine LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := (BHMVSpace.hopfPairing s R A u).comp
      (SkeinModule.map _ s.upperOrientation R A (raise s 1))) (g' := 0) fun K => ?_) x
  have hV := FramedLink.coe_map hks hki hko K
  have hd : Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3)))
      ((K.map k : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hV, Set.disjoint_right]
    rintro _ ⟨q, -, rfl⟩ hq
    have h := normSq₂_toSphere_lt he hq
    rw [hk, (hn q).1, (hn q).2] at h
    linarith [mul_one_sub_weight_le (t := upperCollar q.2 + 9 * 1 ^ 2)
      (by linarith [upperCollar_pos q.2])]
  rw [LinearMap.comp_apply, SkeinModule.map_mk (hr 1) (injective_raise 1) (preserves_raise 1),
    ← map_pairing he hl ho R A hd, hu _ hd, map_zero, LinearMap.zero_apply]
  rw [FramedLink.coe_map (hr 1) (injective_raise 1) (preserves_raise 1), hV, image_image,
    image_image]
  simp only [hk]

omit hb in
/-- Every skein of the handlebody comes from the first solid torus, by shrinking. -/
theorem map_toHandlebody_map_coreMap (v : SkeinModule (standardHandlebodiesOrientation [1]) R A) :
    SkeinModule.map s.lowerOrientation (standardHandlebodiesOrientation [1]) R A
      (toHandlebody he hl) (SkeinModule.map (standardHandlebodiesOrientation [1])
        s.lowerOrientation R A (coreMap he hl) v) = v := by
  have h := SkeinModule.map_comp (R := R) (A := A) (contMDiff_toHandlebody he hl)
    (injective_toHandlebody he hl) (preserves_toHandlebody he hl ho) (contMDiff_coreMap he hl)
    (injective_coreMap he hl) (preserves_coreMap he hl ho)
  rw [toHandlebody_comp_coreMap, ← SkeinModule.map_eq_of_family (G := shrinkHandlebody)
    contMDiff_shrinkHandlebody (fun u _ => injective_shrinkHandlebody u)
    (fun u _ => preserves_shrinkHandlebody u), shrinkHandlebody_zero, SkeinModule.map_id] at h
  exact (LinearMap.congr_fun h v).symm

/-- The skeins of the first solid torus that are zero in the state space of the handlebody. -/
theorem kernel_eq_ker : BHMVSpace.kernel s R A = LinearMap.ker
    ((StandardStateSpace.radical [1] R A).mkQ ∘ₗ SkeinModule.map s.lowerOrientation
      (standardHandlebodiesOrientation [1]) R A (toHandlebody he hl)) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨map_mem_radical he hl hb ho R A, mem_kernel_of_map_mem_radical he hl hb ho R A⟩

/-- The space of the splitting as the state space of the handlebody. -/
def stateSpaceEquiv : BHMVSpace s R A ≃ₗ[R] StandardStateSpace [1] R A :=
  (Submodule.quotEquivOfEq _ _ (kernel_eq_ker he hl hb ho R A)).trans
    (LinearMap.quotKerEquivOfSurjective _ ((Submodule.mkQ_surjective _).comp
      fun v => ⟨_, map_toHandlebody_map_coreMap he hl ho R A v⟩))

/-- The vector of a link of the first solid torus becomes that of its image. -/
theorem stateSpaceEquiv_ofLink (L : FramedLink (𝓡 3) s.lower) :
    stateSpaceEquiv he hl hb ho R A (BHMVSpace.ofLink s R A L) =
      StandardStateSpace.ofLink R A (L.map (toHandlebody he hl)) :=
  congrArg Submodule.Quotient.mk (SkeinModule.map_mk (contMDiff_toHandlebody he hl)
    (injective_toHandlebody he hl) (preserves_toHandlebody he hl ho) L)

end Export.StandardTorus

end
