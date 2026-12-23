/-
Pushforwards of cyclic subquotients restricted to a section of a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardSupport
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# Pushforwards of cyclic subquotients restricted to a section of a projection

Let `T` be cyclic with ideal `I` on every open of the second factor, and let `K` cut out a
subscheme of the product whose part over each intersection of charts is the piece of that of `I`
where functions `g` are invertible, the `g` generating the unit ideal with `I`.  Then the derived
pushforward of `T` pulled back and restricted to `K` is `T`.

## Main definitions and results

* `GradedRingDiagram.Subquotient.IsCyclicBy.restrictTo`
* `GradedRingDiagram.Subquotient.sndUnit`: pulling sections back to the opens over the charts.
* `GradedRingDiagram.Subquotient.nonempty_derivedPushforwardSnd_restrictTo_iso`
-/

open CategoryTheory Matrix TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P : Type} [Preorder P] {Z : GradedRingDiagram P} {κ : Type} [Fintype κ]

/-- The restriction of a cyclic subquotient to a closed subscheme is cyclic, the ideals adding. -/
theorem IsCyclicBy.restrictTo {S : Z.Subquotient κ} {U : P} {c φ : κ → Z.ring U} {η : ℤ}
    {I : Ideal (Z.ring U)} (h : S.IsCyclicBy U c φ η I) (K : ∀ U, Ideal (Z.ring U))
    (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, Z.res h x ∈ K V) (hc : HasComponents (K U)) :
    (S.restrictTo K hK).IsCyclicBy U c φ η (I ⊔ K U) where
  mem_num := h.mem_num
  isHomogeneous := h.isHomogeneous
  isHomogeneous_form := h.isHomogeneous_form
  dot_eq_one := h.dot_eq_one
  hasComponents := h.hasComponents.sup hc
  dot_den v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [dotProduct_add]
    refine add_mem (Ideal.mem_sup_left (h.dot_den a ha)) (Ideal.mem_sup_right ?_)
    refine Submodule.smul_induction_on hb (fun r hr u _ => ?_) fun x y hx hy => ?_
    · rw [dotProduct_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [dotProduct_add]
      exact add_mem hx hy
  smul_mem a ha := by
    obtain ⟨b, hb, b', hb', rfl⟩ := Submodule.mem_sup.1 ha
    rw [add_smul]
    exact add_mem (Submodule.mem_sup_left (h.smul_mem b hb))
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hb' h.mem_num))
  sub_mem v hv := Submodule.mem_sup_left (h.sub_mem v hv)

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  (T : Y.Subquotient κ) (K : ∀ U, Ideal ((X.prod Y).ring U))
  (hK : ∀ {U V} (h : U ≤ V), ∀ x ∈ K U, (X.prod Y).res h x ∈ K V)

omit [Fintype κ] [LinearOrder ι] in
theorem sndPull_mem (S : Finset ι) {A : Y.Site} {v : κ → Y.ring A.pos} (hv : v ∈ T.weightPart A) :
    (sndRing X Y A.pos (chartPos S) ∘ v) ∈
      ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).weightPart (siteAt X Y (chartPos S) A) :=
  ⟨Submodule.subset_span ⟨v, hv.1, rfl⟩, fun i => one_tmul_mem_piece (hv.2 i)⟩

/-- The sections over an open, pulled back to the opens over the intersections of charts. -/
def sndPullValue (S : Finset ι) (A : Y.Site) :
    T.toModule.obj.obj A →ₗ[ℂ]
      ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).toModule.obj.obj
        (siteAt X Y (chartPos S) A) :=
  Submodule.mapQ _ _
    ({ toFun := fun v => ⟨_, sndPull_mem T K hK S v.2⟩
       map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
       map_smul' := fun r v => Subtype.ext (funext fun i =>
        map_smul (Algebra.TensorProduct.includeRight :
          Y.ring A.pos →ₐ[ℂ] X.ring (chartPos S) ⊗[ℂ] Y.ring A.pos) r (v.1 i)) } :
      T.weightPart A →ₗ[ℂ] _)
    fun v hv => Submodule.mem_sup_left (Submodule.subset_span ⟨v.1, hv, rfl⟩)

omit [Fintype κ] [LinearOrder ι] in
theorem sndPullValue_map {S S' : Finset ι} (h : chartPos S ≤ chartPos S') {A B : Y.Site}
    (t : A ⟶ B) (x : T.toModule.obj.obj A) :
    ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).toModule.obj.map (siteHom h t)
        (sndPullValue T K hK S A x) = sndPullValue T K hK S' B (T.toModule.obj.map t x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show act (siteHom h t) (sndRing X Y A.pos (chartPos S) ∘ v.1) =
    sndRing X Y B.pos (chartPos S') ∘ act t v.1
  by_cases hAB : A.pos ≤ B.pos
  · rw [act_of_le _ (show (siteAt X Y (chartPos S) A).pos ≤ (siteAt X Y (chartPos S') B).pos from
      ⟨h, hAB⟩), act_of_le t hAB]
    funext i
    show ((1 : X.ring (chartPos S')) ⊗ₜ[ℂ] t.1) *
        Algebra.TensorProduct.map (X.res h) (Y.res hAB) (1 ⊗ₜ[ℂ] v.1 i) =
      (1 : X.ring (chartPos S')) ⊗ₜ[ℂ] (t.1 * Y.res hAB (v.1 i))
    rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [act_of_not_le _ (fun h' : (siteAt X Y (chartPos S) A).pos ≤
      (siteAt X Y (chartPos S') B).pos => hAB h'.2), act_of_not_le t hAB]
    exact funext fun i => (map_zero (sndRing X Y B.pos (chartPos S'))).symm

/-- **Pulling sections back** to the opens over an intersection of charts. -/
def sndUnit (S : Finset ι) :
    T.toModule ⟶ sndObj chartPos ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).toModule S :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (LinearMap.pi fun _ => sndPullValue T K hK S A)
      naturality := fun _ _ t => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun _ =>
        (sndPullValue_map T K hK le_rfl t x).symm }

omit [Fintype κ] [LinearOrder ι] in
theorem sndUnit_trans {S S' : Finset ι} (hS : S.Nonempty) (h : S ⊆ S') :
    sndUnit T K hK S ≫ sndTrans chartPos (fun hS h => chartPos_mono hS h) _ h =
      sndUnit T K hK S' :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A => ModuleCat.hom_ext <|
    LinearMap.ext fun x => sndAt_ext fun hS' => by
      refine (sndTrans_apply chartPos (fun hS h => chartPos_mono hS h) _ h hS hS' A _).trans ?_
      refine (sndPullValue_map T K hK (chartPos_mono hS h) (𝟙 A) x).trans ?_
      show sndPullValue T K hK S' A (T.toModule.obj.map (𝟙 A) x) = _
      rw [T.toModule.obj.map_id]
      rfl

/-- **The pushforward of a cyclic subquotient on a section of the projection.** -/
theorem nonempty_derivedPushforwardSnd_restrictTo_iso
    (hc : ∀ U, HasComponents (K U))
    (hT : ∀ V : Q, ∃ (c φ : κ → Y.ring V) (η : ℤ) (I : Ideal (Y.ring V)),
      T.IsCyclicBy V c φ η I ∧ ∃ g : ι → Y.ring V, Ideal.span (Set.range g) ⊔ I = ⊤ ∧
        ∀ (S : Finset ι), S.Nonempty →
          (∀ r ∈ I, sndRing X Y V (chartPos S) r ∈ K (chartPos S, V)) ∧
          IsUnit (Ideal.Quotient.mk (K (chartPos S, V))
            (sndRing X Y V (chartPos S) (∏ i ∈ S, g i))) ∧
          (∀ x, ∃ (n : ℕ) (r : Y.ring V),
            sndRing X Y V (chartPos S) ((∏ i ∈ S, g i) ^ n) * x -
              sndRing X Y V (chartPos S) r ∈ K (chartPos S, V)) ∧
          ∀ r, sndRing X Y V (chartPos S) r ∈ K (chartPos S, V) →
            ∃ n : ℕ, (∏ i ∈ S, g i) ^ n * r ∈ I) :
    Nonempty ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).toModule) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj T.toModule) := by
  refine nonempty_derivedPushforwardSnd_single_iso _ _ (fun S _ => sndUnit T K hK S)
    (fun hS h => sndUnit_trans T K hK hS h) fun V => ?_
  obtain ⟨c, φ, η, I, hTc, g, hspan, hg⟩ := hT V
  refine ⟨g, I, hspan, fun b hb x => ?_, fun S hS => ?_⟩
  · refine hTc.totEquiv.injective ?_
    rw [map_zero, map_smul]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (hTc.totEquiv x)
    rw [← hr]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right r I hb)
  obtain ⟨hIK, hunit, hsurj, hker⟩ := hg S hS
  let q : Y.ring V →+* (X.prod Y).ring (chartPos S, V) := sndRing X Y V (chartPos S)
  let M := ((T.pullbackSpan (Map.snd X Y)).restrictTo K hK).toModule
  let KS := K (chartPos S, V)
  let gS := ∏ i ∈ S, g i
  -- the sections over `V` of the restriction to `S` are the ring modulo `K`
  have hS' := ((hTc.pullback (Map.snd X Y) (V := (chartPos S, V))).restrictTo K hK
    (hc (chartPos S, V)))
  have hsup : I.map (Algebra.TensorProduct.includeRight :
      Y.ring V →ₐ[ℂ] X.ring (chartPos S) ⊗[ℂ] Y.ring V).toRingHom ⊔ KS = KS :=
    sup_eq_right.2 (Ideal.map_le_iff_le_comap.2 hIK)
  let eM : Tot M (chartPos S, V) ≃ₗ[(X.prod Y).ring (chartPos S, V)]
      (X.prod Y).ring (chartPos S, V) ⧸ KS :=
    hS'.totEquiv.trans (Submodule.quotEquivOfEq _ _ hsup)
  let e : Tot (sndObj chartPos M S) V → (X.prod Y).ring (chartPos S, V) ⧸ KS := fun z =>
    eM (valueAt (sndToCech chartPos V M S z) hS)
  have he_add : ∀ z z', e (z + z') = e z + e z' := fun z z' =>
    (congrArg eM (congrArg (fun w => valueAt w hS) (map_add _ z z'))).trans (map_add eM _ _)
  have he_smul : ∀ (b : Y.ring V) z, e (b • z) = Ideal.Quotient.mk KS (q b) * e z := fun b z =>
    (congrArg eM (congrArg (fun w => valueAt w hS) (map_smul _ b z))).trans
      ((map_smul eM (q b) _).trans (Algebra.smul_def _ _))
  have he_bij : Function.Bijective e := by
    refine ⟨fun z z' hz => ?_, fun y => ?_⟩
    · exact (sndToCech_bijective chartPos V M S).1
        (valueAt_ext fun _ => eM.injective hz)
    · obtain ⟨z, hz⟩ := (sndToCech_bijective chartPos V M S).2 (fun _ => eM.symm y)
      exact ⟨z, (congrArg eM (congrArg (fun w => valueAt w hS) hz)).trans (eM.apply_symm_apply y)⟩
  have he_tot : ∀ (w : Tot T.toModule V) (r : Y.ring V), hTc.totEquiv w = Ideal.Quotient.mk I r →
      e (totMap V (sndUnit T K hK S) w) = Ideal.Quotient.mk KS (q r) := by
    intro w r hw
    suffices key : ∀ w, ∃ r, hTc.totEquiv w = Ideal.Quotient.mk I r ∧
        e (totMap V (sndUnit T K hK S) w) = Ideal.Quotient.mk KS (q r) by
      obtain ⟨r', h₁, h₂⟩ := key w
      refine h₂.trans (Ideal.Quotient.eq.2 ?_)
      rw [← map_sub]
      exact hIK _ (Ideal.Quotient.eq.1 (h₁.symm.trans hw))
    intro w
    induction w using DirectSum.induction_on with
    | zero =>
      refine ⟨0, by rw [map_zero, map_zero], ?_⟩
      rw [map_zero, map_zero, map_zero]
      exact (congrArg eM (congrArg (fun w => valueAt w hS) (map_zero _))).trans (map_zero eM)
    | add w w' hw hw' =>
      obtain ⟨a, ha, ha'⟩ := hw
      obtain ⟨b, hb, hb'⟩ := hw'
      exact ⟨a + b, by rw [map_add, ha, hb, map_add],
        by rw [map_add, he_add, ha', hb', map_add, map_add]⟩
    | of d x =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨_, hTc.totEquiv_totOf d v, ?_⟩
      refine (congrArg e (show totMap V (sndUnit T K hK S) (totOf _ V d (Submodule.Quotient.mk v)) =
        totOf _ V d ((sndUnit T K hK S).hom.app ⟨V, d⟩ (Submodule.Quotient.mk v)) from
          totMapLin_totOf _ _ _)).trans ?_
      refine (congrArg eM (sndToCechLin_totOf chartPos V M S d _ ⟨hS⟩)).trans ?_
      refine ((congrArg (Submodule.quotEquivOfEq _ _ hsup)
        (hS'.totEquiv_totOf d ⟨_, sndPull_mem T K hK S v.2⟩)).trans
          (Submodule.quotEquivOfEq_mk _ _ hsup _)).trans ?_
      exact congrArg (Ideal.Quotient.mk KS) (q.map_dotProduct φ v.1).symm
  refine ⟨fun b => ?_, fun z => ?_, fun {w w'} hww => ?_⟩
  · obtain ⟨_, n, rfl⟩ := b
    refine (Module.End.isUnit_iff _).2 ?_
    have hu : IsUnit (Ideal.Quotient.mk KS (q (gS ^ n))) := by
      rw [map_pow, map_pow]; exact hunit.pow n
    refine ⟨fun z z' hz => he_bij.1 (hu.mul_left_cancel ?_), fun z => ?_⟩
    · exact (he_smul _ z).symm.trans ((congrArg e hz).trans (he_smul _ z'))
    · obtain ⟨z', hz'⟩ := he_bij.2 (hu.unit⁻¹ * e z)
      refine ⟨z', he_bij.1 ((he_smul _ z').trans ?_)⟩
      rw [hz', ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e z)
    obtain ⟨n, r, hr⟩ := hsurj x
    obtain ⟨w, hw⟩ := hTc.totEquiv.surjective (Ideal.Quotient.mk I r)
    refine ⟨(w, ⟨gS ^ n, n, rfl⟩), he_bij.1 ((he_smul _ z).trans ?_)⟩
    rw [he_tot w r hw, ← hx, ← map_mul]
    exact Ideal.Quotient.eq.2 hr
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (hTc.totEquiv w)
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (hTc.totEquiv w')
    have hmem : q (r - r') ∈ KS := by
      rw [map_sub]
      exact Ideal.Quotient.eq.1
        ((he_tot w r hr.symm).symm.trans ((congrArg e hww).trans (he_tot w' r' hr'.symm)))
    obtain ⟨n, hn⟩ := hker _ hmem
    refine ⟨⟨gS ^ n, n, rfl⟩, hTc.totEquiv.injective ?_⟩
    show hTc.totEquiv (gS ^ n • w) = hTc.totEquiv (gS ^ n • w')
    rw [map_smul, map_smul, ← hr, ← hr']
    exact Ideal.Quotient.eq.2 (by simpa [mul_sub] using hn)

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
