import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Stratum
import Canon.Lemmas.Bordism.Higher.FramedFamily
import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Strata pulled back along automorphisms of their vectors

A continuous permutation of the vectors of a stratum that keeps times and is linear over a
permutation of the points is a homeomorphism of the vectors, and the values read after it make
the same doubles a stratum again.

## Main definitions

* `CobordismSingularities.Extend.IsFibreAut V M`: such permutations.

## Main results

* `CobordismSingularities.Extend.IsFibreAut.exists_inverse`: the inverse is one.
* `CobordismSingularities.Extend.IsFibreAut.isBundleStratum`: the pulled back stratum.
-/

open Bundle Filter HigherBord Set Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n l : ℕ}

/-- A continuous permutation of a set of vectors that keeps times and is linear over a permutation
of the points. -/
structure IsFibreAut (V : Set (TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))))
    (M : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))) :
    Prop where
  bijOn : BijOn M V V
  time : ∀ y ∈ V, (M y).1.2 = y.1.2 ∧ (M y).2.2 = y.2.2
  fst_eq : ∀ y ∈ V, ∀ y' ∈ V, y.1 = y'.1 → (M y).1 = (M y').1
  linear : ∀ y ∈ V, ∀ y' ∈ V, y.1 = y'.1 → ∀ c c' : ℝ,
    (M (y.1, c • y.2 + c' • y'.2)).2 = c • (M y).2 + c' • (M y').2
  continuousOn : ContinuousOn M V

/-- The identity is an automorphism. -/
theorem isFibreAut_id (V : Set (TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)))) :
    IsFibreAut V fun y => y :=
  ⟨bijOn_id V, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => rfl,
    continuousOn_id⟩

variable {j c r m : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {σ : PBordSimplex r (n - j) n K l} {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
  {M : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))}

/-- Extending points and vectors to `ℝ^∞` is continuous. -/
theorem continuous_vecToInf : Continuous (vecToInf (n := n) (l := l) r) := by
  have h : Continuous (extendZero r) := continuous_pi fun q => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  exact ((h.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk
    ((h.comp continuous_snd.fst).prodMk continuous_snd.snd)

/-- An automorphism read on the vectors in `ℝ^r` is a homeomorphism of the vectors of the part in
the orthant, linear at every point. -/
theorem exists_homeomorph_cornerBundle (hG : IsBundleGraph σ c G)
    (hM : IsFibreAut (Prod.fst '' G) M) :
    ∃ Φ : cornerBundle σ.M c ≃ₜ cornerBundle σ.M c,
      (∀ q, vecToInf r (Φ q).1 = M (vecToInf r q.1)) ∧
      ∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
        ∃ (x' : Total r n l) (e : verticalSpace σ.M x ≃ₗ[ℝ] verticalSpace σ.M x'),
          (x' ∈ σ.M ∧ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x'.1 p) ∧
          ∀ q : cornerBundle σ.M c, ∀ hq : q.1.1 = x,
            (Φ q).1 = (x', (e ⟨q.1.2, hq ▸ q.2.1.2⟩ : (Fin r → ℝ) × (Fin n → ℝ))) := by
  obtain ⟨F, -, -, rfl⟩ := hG
  have hV : Prod.fst '' range (fun q : cornerBundle σ.M c =>
      (((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) :
        GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) = vecToInf r '' cornerBundle σ.M c := by
    rw [← range_comp, image_eq_range]
    rfl
  rw [hV] at hM
  let V := vecToInf r '' cornerBundle σ.M c
  have hVm : ∀ q : cornerBundle σ.M c, vecToInf r q.1 ∈ V := fun q => ⟨q.1, q.2, rfl⟩
  have hback : ∀ y ∈ V, vecRestrict r y ∈ cornerBundle σ.M c ∧
      vecToInf r (vecRestrict r y) = y := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(vecRestrict_vecToInf q).symm ▸ hq, by rw [vecRestrict_vecToInf]⟩
  let f : cornerBundle σ.M c → cornerBundle σ.M c := fun q =>
    ⟨vecRestrict r (M (vecToInf r q.1)), (hback _ (hM.bijOn.mapsTo (hVm q))).1⟩
  have hf : ∀ q, vecToInf r (f q).1 = M (vecToInf r q.1) := fun q =>
    (hback _ (hM.bijOn.mapsTo (hVm q))).2
  have hfc : Continuous f := Continuous.subtype_mk (continuous_vecRestrict.comp
    (hM.continuousOn.comp_continuous (continuous_vecToInf.comp continuous_subtype_val) hVm)) _
  have hinj : Function.Injective (vecToInf (n := n) (l := l) r) :=
    Function.LeftInverse.injective (g := vecRestrict r) vecRestrict_vecToInf
  have hfb : Function.Bijective f := by
    refine ⟨fun q q' h => Subtype.ext (hinj (hM.bijOn.injOn (hVm q) (hVm q') ?_)), fun q => ?_⟩
    · rw [← hf, ← hf, h]
    · obtain ⟨_, ⟨q', hq', rfl⟩, he⟩ := hM.bijOn.surjOn (hVm q)
      exact ⟨⟨q', hq'⟩, Subtype.ext (hinj ((hf _).trans he))⟩
  have htime : ∀ q, (f q).1.1.2 = q.1.1.2 := fun q => (hM.time _ (hVm q)).1
  have hfib : ∀ q q' : cornerBundle σ.M c, q.1.1 = q'.1.1 → (f q).1.1 = (f q').1.1 :=
    fun q q' h => Total.toInf_injective ((congrArg Prod.fst (hf q)).trans ((hM.fst_eq _ (hVm q) _
      (hVm q') (congrArg Total.toInf h)).trans (congrArg Prod.fst (hf q')).symm))
  have hlin : ∀ (q q' : cornerBundle σ.M c) (a a' : ℝ) (q'' : cornerBundle σ.M c),
      q'.1.1 = q.1.1 → q''.1 = (q.1.1, a • q.1.2 + a' • q'.1.2) →
        (f q'').1.2 = a • (f q).1.2 + a' • (f q').1.2 := by
    intro q q' a a' q'' h h''
    have hz : ∀ (a a' : ℝ) (u u' : Fin r → ℝ),
        extendZero r (a • u + a' • u') = a • extendZero r u + a' • extendZero r u' := by
      intro a a' u u'
      funext p
      by_cases hp : p < r <;> simp [extendZero, hp]
    have e : vecToInf r q''.1 = ((vecToInf r q.1).1,
        a • (vecToInf r q.1).2 + a' • (vecToInf r q'.1).2) := by
      rw [h'']
      exact Prod.ext rfl (Prod.ext (hz a a' _ _) rfl)
    have hM' := hM.linear _ (hVm q) _ (hVm q') (congrArg Total.toInf h.symm) a a'
    rw [← e, ← hf, ← hf, ← hf] at hM'
    exact Prod.ext (extendZero_injective r ((congrArg Prod.fst hM').trans (hz a a' _ _).symm))
      (congrArg Prod.snd hM' :)
  let χ : cornerBundle σ.M c ≃ cornerBundle σ.M c := Equiv.ofBijective f hfb
  have hχ : ∀ q, f (χ.symm q) = q := χ.apply_symm_apply
  -- the points of the inverse
  have hclosed : IsClosed {x : Total r n l | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
  let f₀ : Total r n l → Total r n l := fun x => (vecRestrict r (M (vecToInf r (x, 0)))).1
  let C₀ := σ.M ∩ {x : Total r n l | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}
  have hz0 : ∀ x ∈ C₀, ((x, 0) : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) ∈
      cornerBundle σ.M c := fun x hx => ⟨⟨hx.1, zero_mem _⟩, hx.2⟩
  have hf₀ : ∀ q : cornerBundle σ.M c, f₀ q.1.1 = (f q).1.1 := fun q =>
    hfib ⟨(q.1.1, 0), hz0 _ ⟨q.2.1.1, q.2.2⟩⟩ q rfl
  have hf₀c : ContinuousOn f₀ C₀ := (continuous_fst.comp continuous_vecRestrict).comp_continuousOn
    (hM.continuousOn.comp (continuous_vecToInf.comp (continuous_id.prodMk continuous_const)
      ).continuousOn fun x hx => ⟨_, hz0 x hx, rfl⟩)
  have hf₀inj : InjOn f₀ C₀ := by
    intro x hx x' hx' h
    obtain ⟨u, hu⟩ : ∃ q : cornerBundle σ.M c, q.1 = (x, 0) := ⟨⟨_, hz0 x hx⟩, rfl⟩
    obtain ⟨u', hu'⟩ : ∃ q : cornerBundle σ.M c, q.1 = (x', 0) := ⟨⟨_, hz0 x' hx'⟩, rfl⟩
    have h0 : ∀ q : cornerBundle σ.M c, q.1.2 = 0 → (f q).1.2 = 0 := fun q hq => by
      simpa using hlin q q 0 0 q rfl (Prod.ext rfl (by simp [hq]))
    have he : f u = f u' := Subtype.ext (Prod.ext
      (by rw [← hf₀, ← hf₀, hu, hu']; exact h) (by rw [h0 u (by rw [hu]), h0 u' (by rw [hu'])]))
    have := congrArg (fun q => q.1.1) (hfb.1 he)
    rwa [hu, hu'] at this
  have hpt : Continuous fun q : cornerBundle σ.M c => (χ.symm q).1.1 := by
    have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
    refine continuous_iff_continuousAt.2 fun q W hW => ?_
    obtain ⟨Q, hQ, hqQ, hQI⟩ := exists_compact_subset (isOpen_boxes σ.I)
      (σ.subset_box _ q.2.1.1)
    set x₀ := (χ.symm q).1.1
    have hC : IsCompact ((C₀ ∩ Prod.snd ⁻¹' Q) \ interior W) := by
      refine IsCompact.diff ?_ isOpen_interior
      rw [show C₀ ∩ Prod.snd ⁻¹' Q = σ.M ∩ Prod.snd ⁻¹' Q ∩
        {x : Total r n l | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p} from inter_right_comm _ _ _]
      exact (σ.proper Q hQI hQ).inter_right hclosed
    have hbad : IsClosed (f₀ '' ((C₀ ∩ Prod.snd ⁻¹' Q) \ interior W)) :=
      (hC.image_of_continuousOn (hf₀c.mono fun x hx => hx.1.1)).isClosed
    have hnot : q.1.1 ∉ f₀ '' ((C₀ ∩ Prod.snd ⁻¹' Q) \ interior W) := by
      rintro ⟨x, ⟨⟨hx, -⟩, hxW⟩, he⟩
      refine hxW ?_
      rw [hf₀inj hx ⟨(χ.symm q).2.1.1, (χ.symm q).2.2⟩ (he.trans (by rw [hf₀, hχ]))]
      exact mem_interior_iff_mem_nhds.2 hW
    refine Filter.mem_map.2 (mem_of_superset (((continuous_fst.comp
      continuous_subtype_val).continuousAt (x := q)).preimage_mem_nhds
      (inter_mem (hbad.isOpen_compl.mem_nhds hnot)
        ((isOpen_interior.preimage continuous_snd).mem_nhds
          (show q.1.1 ∈ Prod.snd ⁻¹' interior Q from hqQ)))) fun q' hq' => ?_)
    by_contra hxW
    refine hq'.1 ⟨(χ.symm q').1.1, ⟨⟨⟨(χ.symm q').2.1.1, (χ.symm q').2.2⟩, ?_⟩,
      fun h => hxW (interior_subset (s := W) h)⟩, by rw [hf₀, hχ]; exact rfl⟩
    have := htime (χ.symm q')
    rw [hχ] at this
    show (χ.symm q').1.1.2 ∈ Q
    rw [← this]
    exact interior_subset hq'.2
  -- the vectors of the inverse
  let P : Total r n l → ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun x =>
    CobordismProgram.LongManifold.verticalProjection σ.M x
  have hsubm : CobordismProgram.LongManifold.IsSubmersed (n - j) σ.M := σ.submersion
  let lift : cornerBundle σ.M c → ((Fin r → ℝ) × (Fin n → ℝ)) → cornerBundle σ.M c := fun q u =>
    ⟨((χ.symm q).1.1, P (χ.symm q).1.1 u), ⟨(χ.symm q).2.1.1,
      CobordismProgram.LongManifold.verticalProjection_mem _ _⟩, (χ.symm q).2.2⟩
  have hL : ∀ q u u' (a a' : ℝ), (f (lift q (a • u + a' • u'))).1.2 =
      a • (f (lift q u)).1.2 + a' • (f (lift q u')).1.2 := fun q u u' a a' =>
    hlin (lift q u) (lift q u') a a' _ rfl (Prod.ext rfl
      (show P _ (a • u + a' • u') = a • P _ u + a' • P _ u' by simp))
  let L : cornerBundle σ.M c → ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    fun q => LinearMap.toContinuousLinearMap
      { toFun := fun u => (f (lift q u)).1.2
        map_add' := fun u u' => by simpa using hL q u u' 1 1
        map_smul' := fun a u => by simpa using hL q u u a 0 }
  have hvec : Continuous fun q : cornerBundle σ.M c => (χ.symm q).1.2 := by
    have hPc : Continuous fun q : cornerBundle σ.M c => P (χ.symm q).1.1 :=
      Continuous.comp
        (g := fun x : σ.M => CobordismProgram.LongManifold.verticalProjection σ.M x.1)
        (f := fun q : cornerBundle σ.M c => (⟨(χ.symm q).1.1, (χ.symm q).2.1.1⟩ : σ.M))
        (CobordismProgram.LongManifold.continuous_verticalProjection hsubm) (hpt.subtype_mk _)
    have hLc : Continuous L := by
      refine continuous_clm_apply.2 fun u => ?_
      exact (continuous_snd.comp continuous_subtype_val).comp (hfc.comp
        ((hpt.prodMk ((hPc.clm_apply continuous_const))).subtype_mk _))
    refine EmbeddedFamily.continuous_of_injective_apply
      (A := fun q => (L q).prod (ContinuousLinearMap.id ℝ _ - P (χ.symm q).1.1))
      (u := fun q => (q.1.2, 0)) ?_ ((continuous_snd.comp continuous_subtype_val).prodMk
        continuous_const) (fun q => ?_) fun q => ?_
    · exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (hLc.prodMk (continuous_const.sub hPc))
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have h1 : (f (lift q u)).1.2 = 0 := congrArg Prod.fst hu
      have h2 : u - P (χ.symm q).1.1 u = 0 := congrArg Prod.snd hu
      have h0 : (f (lift q 0)).1.2 = 0 := (L q).map_zero
      have he : f (lift q u) = f (lift q 0) :=
        Subtype.ext (Prod.ext (hfib _ _ rfl) (h1.trans h0.symm))
      have hPu := congrArg (fun z : cornerBundle σ.M c => z.1.2) (hfb.1 he)
      exact (sub_eq_zero.1 h2).trans (hPu.trans (map_zero (P (χ.symm q).1.1)))
    · have hP : P (χ.symm q).1.1 (χ.symm q).1.2 = (χ.symm q).1.2 :=
        CobordismProgram.LongManifold.verticalProjection_eq_self (χ.symm q).2.1.2
      have hl : lift q (χ.symm q).1.2 = χ.symm q := Subtype.ext (Prod.ext rfl hP)
      show ((f (lift q (χ.symm q).1.2)).1.2, (χ.symm q).1.2 - P _ (χ.symm q).1.2) = _
      rw [hl, hχ, hP, sub_self]
  let Φ : cornerBundle σ.M c ≃ₜ cornerBundle σ.M c :=
    { toEquiv := χ
      continuous_toFun := hfc
      continuous_invFun := continuous_induced_rng.2 (hpt.prodMk hvec) }
  refine ⟨Φ, hf, fun x hx hpos => ?_⟩
  let q₀ : cornerBundle σ.M c := ⟨(x, 0), hz0 x ⟨hx, hpos⟩⟩
  let x' := (f q₀).1.1
  have hat : ∀ u : verticalSpace σ.M x, (f ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩).1.1 = x' :=
    fun u => hfib _ _ rfl
  let g : verticalSpace σ.M x →ₗ[ℝ] verticalSpace σ.M x' :=
    { toFun := fun u => ⟨(f ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩).1.2,
        hat u ▸ (f ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩).2.1.2⟩
      map_add' := fun u u' => Subtype.ext (by
        simpa using hlin ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩ ⟨(x, u'.1), ⟨hx, u'.2⟩, hpos⟩ 1 1
          ⟨(x, (u + u').1), ⟨hx, (u + u').2⟩, hpos⟩ rfl (by simp))
      map_smul' := fun a u => Subtype.ext (by
        simpa using hlin ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩ ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩ a 0
          ⟨(x, (a • u).1), ⟨hx, (a • u).2⟩, hpos⟩ rfl (by simp)) }
  have hg : Function.Bijective g := by
    refine ⟨fun u u' h => ?_, fun v => ?_⟩
    · have he : f ⟨(x, u.1), ⟨hx, u.2⟩, hpos⟩ = f ⟨(x, u'.1), ⟨hx, u'.2⟩, hpos⟩ :=
        Subtype.ext (Prod.ext ((hat u).trans (hat u').symm) (congrArg Subtype.val h :))
      exact Subtype.ext (congrArg (fun z : cornerBundle σ.M c => z.1.2) (hfb.1 he))
    · obtain ⟨⟨⟨y, u⟩, hy⟩, he⟩ := hfb.2 ⟨(x', v.1), ⟨(f q₀).2.1.1, v.2⟩, (f q₀).2.2⟩
      have hyx : y = x := by
        refine hf₀inj ⟨hy.1.1, hy.2⟩ ⟨hx, hpos⟩ ?_
        exact (hf₀ ⟨(y, u), hy⟩).trans ((congrArg (fun z : cornerBundle σ.M c => z.1.1) he).trans
          (hf₀ q₀).symm)
      subst hyx
      exact ⟨⟨u, hy.1.2⟩, Subtype.ext (congrArg (fun z : cornerBundle σ.M c => z.1.2) he)⟩
  refine ⟨x', LinearEquiv.ofBijective g hg, ⟨(f q₀).2.1.1, (f q₀).2.2⟩, fun q hq => ?_⟩
  obtain ⟨⟨y, u⟩, hy⟩ := q
  obtain rfl : y = x := hq
  exact Prod.ext (hat ⟨u, hy.1.2⟩) rfl

variable {I : ∀ d : Fin n, IntSimplex (K d) l}
  {Gs : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- An automorphism of the vectors of a stratum has a continuous inverse. -/
theorem IsFibreAut.exists_continuousOn_inverse (h : IsBundleStratum c I Gs) {β : Fin m}
    (hM : IsFibreAut (Prod.fst '' Gs β) M) :
    ∃ N, ContinuousOn N (Prod.fst '' Gs β) ∧
      ∀ y ∈ Prod.fst '' Gs β, N y ∈ Prod.fst '' Gs β ∧ N (M y) = y ∧ M (N y) = y := by
  classical
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_cornerBundle (hσ β).2.2 hM
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  have hV : Prod.fst '' Gs β = vecToInf r '' cornerBundle (σ β).M c := by
    rw [hG, ← range_comp, image_eq_range]
    rfl
  rw [hV]
  let N := fun y => if hy : vecRestrict r y ∈ cornerBundle (σ β).M c then
    vecToInf r (Φ.symm ⟨_, hy⟩).1 else y
  have hN : ∀ q : cornerBundle (σ β).M c, N (vecToInf r q.1) = vecToInf r (Φ.symm q).1 :=
    fun q => by
      simp only [N, dif_pos (show vecRestrict r (vecToInf r q.1) ∈ cornerBundle (σ β).M c by
        rw [vecRestrict_vecToInf]; exact q.2)]
      exact congrArg (fun z => vecToInf r (Φ.symm z).1) (Subtype.ext (vecRestrict_vecToInf q.1))
  refine ⟨N, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ y : vecToInf r '' cornerBundle (σ β).M c,
        vecRestrict r y.1 ∈ cornerBundle (σ β).M c := by
      rintro ⟨_, q, hq, rfl⟩
      rw [vecRestrict_vecToInf]
      exact hq
    have he : (vecToInf r '' cornerBundle (σ β).M c).domRestrict N = fun y =>
        vecToInf r (Φ.symm ⟨_, hmem y⟩).1 := funext fun y => dif_pos (hmem y)
    rw [he]
    exact continuous_vecToInf.comp (continuous_subtype_val.comp (Φ.symm.continuous.comp
      ((continuous_vecRestrict.comp continuous_subtype_val).subtype_mk _)))
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨by rw [hN ⟨q, hq⟩]; exact ⟨_, (Φ.symm _).2, rfl⟩, ?_, ?_⟩
    · rw [← hΦ ⟨q, hq⟩, hN, Φ.symm_apply_apply]
    · rw [hN ⟨q, hq⟩, ← hΦ, Φ.apply_symm_apply]

/-- **The inverse of an automorphism of the vectors of a stratum is one.** -/
theorem IsFibreAut.exists_inverse (h : IsBundleStratum c I Gs) {β : Fin m}
    (hM : IsFibreAut (Prod.fst '' Gs β) M) :
    ∃ N, IsFibreAut (Prod.fst '' Gs β) N ∧
      ∀ y ∈ Prod.fst '' Gs β, N (M y) = y ∧ M (N y) = y := by
  obtain ⟨N, hN, hNy⟩ := hM.exists_continuousOn_inverse h
  set V := Prod.fst '' Gs β
  have hsum : ∀ y ∈ V, ∀ y' ∈ V, y.1 = y'.1 → ∀ a a' : ℝ, (y.1, a • y.2 + a' • y'.2) ∈ V := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he a a'
    obtain ⟨_, _, _, -, -, hz''⟩ := exists_smul_add h β hz hz' he a a'
    exact ⟨_, hz'', rfl⟩
  have hpt : ∀ y ∈ V, ∀ y' ∈ V, y.1 = y'.1 → (N y).1 = (N y').1 := by
    intro y hy y' hy' he
    have h0 : ∀ y ∈ V, ((N y).1, 0) ∈ V ∧ M ((N y).1, 0) = (y.1, 0) := fun y hy => by
      obtain ⟨hNm, -, hMN⟩ := hNy y hy
      have hm : ((N y).1, 0) ∈ V := by simpa using hsum _ hNm _ hNm rfl 0 0
      refine ⟨hm, Prod.ext ((hM.fst_eq _ hm _ hNm rfl).trans (congrArg Prod.fst hMN :)) ?_⟩
      simpa using hM.linear _ hNm _ hNm rfl 0 0
    have he' := hM.bijOn.injOn (h0 y hy).1 (h0 y' hy').1
      ((h0 y hy).2.trans (Eq.trans (by rw [he]) (h0 y' hy').2.symm))
    exact (Prod.ext_iff.1 he').1
  refine ⟨N, ⟨⟨fun y hy => (hNy y hy).1, fun y hy y' hy' e => ?_,
    fun y hy => ⟨M y, hM.bijOn.mapsTo hy, (hNy y hy).2.1⟩⟩, fun y hy => ?_, hpt,
    fun y hy y' hy' he a a' => ?_, hN⟩, fun y hy => (hNy y hy).2⟩
  · rw [← (hNy y hy).2.2, ← (hNy y' hy').2.2, e]
  · obtain ⟨hNm, -, hMN⟩ := hNy y hy
    obtain ⟨h1, h2⟩ := hM.time _ hNm
    rw [hMN] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · obtain ⟨hNm, -, hMN⟩ := hNy y hy
    obtain ⟨hNm', -, hMN'⟩ := hNy y' hy'
    have hm := hsum _ hNm _ hNm' (hpt y hy y' hy' he) a a'
    have e : M ((N y).1, a • (N y).2 + a' • (N y').2) = (y.1, a • y.2 + a' • y'.2) := by
      refine Prod.ext ((hM.fst_eq _ hm _ hNm rfl).trans (congrArg Prod.fst hMN :)) ?_
      rw [hM.linear _ hNm _ hNm' (hpt y hy y' hy' he) a a', hMN, hMN']
    rw [← e, (hNy _ hm).2.1]

/-- **The pulled back stratum.** The values read after automorphisms of the vectors give a
stratum with the same doubles. -/
theorem IsFibreAut.isBundleStratum (h : IsBundleStratum c I Gs)
    {Ms : Fin m → TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))}
    (hM : ∀ β, IsFibreAut (Prod.fst '' Gs β) (Ms β))
    {G' : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (hG' : ∀ β z, z ∈ G' β ↔ z.1 ∈ Prod.fst '' Gs β ∧ (Ms β z.1, z.2) ∈ Gs β) :
    IsBundleStratum c I G' := by
  have hun : ∀ β, ∀ z ∈ Gs β, ∀ z' ∈ Gs β, z.1 = z'.1 → z = z' :=
    fun β z hz z' hz' => eq_of_fst_eq h β hz hz'
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, σ, hdisj, fun β => ⟨(hσ β).1, (hσ β).2.1, ?_⟩⟩
  obtain ⟨Φ, hΦ, hlin'⟩ := exists_homeomorph_cornerBundle (hσ β).2.2 (hM β)
  obtain ⟨F, hF, hlin, hG⟩ := (hσ β).2.2
  refine ⟨F ∘ Φ, hF.comp Φ.continuous, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨x', e', ⟨hx', hpos'⟩, he'⟩ := hlin' x hx hpos
    obtain ⟨a, e, he⟩ := hlin x' hx' hpos'
    refine ⟨a, e'.trans e, fun q hq => ?_⟩
    have hq' := he' q hq
    rw [Function.comp_apply, he (Φ q) (congrArg Prod.fst hq')]
    exact congrArg (fun v => TotalSpace.mk a (e v)) (Subtype.ext (congrArg Prod.snd hq'))
  · ext z
    rw [hG' β z]
    constructor
    · rintro ⟨hz, hzM⟩
      rw [hG] at hz
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hz
      have hq' : (Ms β z.1, F (Φ q)) ∈ Gs β := by
        rw [hG]
        refine ⟨Φ q, Prod.ext ((hΦ q).trans ?_) rfl⟩
        rw [← hq]
        rfl
      refine ⟨q, Prod.ext hq ?_⟩
      exact (congrArg Prod.snd (hun β _ hq' _ hzM rfl) :)
    · rintro ⟨q, rfl⟩
      rw [hG]
      exact ⟨⟨_, ⟨q, rfl⟩, rfl⟩, ⟨Φ q, Prod.ext (hΦ q) rfl⟩⟩

end CobordismSingularities.Extend
