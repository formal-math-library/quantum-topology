import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve

/-!
# The determinant of cohomology of a framed module over a point

For `X = Spec k` a module with a frame of `n` sections has a resolution by `n` generators in
degree zero. An automorphism acts on the determinant of cohomology by the determinant of its
matrix in the frame.

## Main statements

* `AlgebraicGeometry.DetCohomology.PointCurve.detCohomologyMap_eq_scale`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.DetCohomology.PointCurve

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {T : Over (Spec (.of k))}
  {E : (Total (𝟙 (Spec (.of k))) T).Modules} {n : ℕ} (e : Fin n → Γ(E, ⊤)) (he : IsFrame E e)

/-- The frame `O^n → 0` of a module with `n` global sections. -/
abbrev sectionsFrame (W : T.left.Opens) : Frame E W :=
  ⟨n, 0, 0, fun i U => resSec E (le_top : box (𝟙 _) T U.1 W ≤ ⊤) (e i), Fin.elim0⟩

/-- Combinations of the global sections are those of the frame. -/
theorem combination₀_sectionsFrame (W : T.left.Opens) (x : Fin n → Γ(T.left, W))
    (U : (Spec (CommRingCat.of k)).affineOpens) :
    combination₀ (sectionsFrame e W).gen₀ x U =
      frameMap E e (le_top : box (𝟙 _) T U.1 W ≤ ⊤) fun i =>
        (pullback.snd (𝟙 (Spec (.of k))) T.hom).appLE W (box (𝟙 _) T U.1 W)
          (box_le_preimage U.1 W) (x i) :=
  rfl

include he in
/-- Sections over the product with the empty open vanish. -/
theorem subsingleton_of_isFrame {A : (Total (𝟙 (Spec (.of k))) T).Opens} (hA : A = ⊥) :
    Subsingleton Γ(E, A) := by
  have : Subsingleton Γ(Total (𝟙 (Spec (.of k))) T, A) := by
    subst hA
    exact inferInstanceAs (Subsingleton Γ(Total (𝟙 (Spec (.of k))) T, ⊥))
  exact (he A le_top).2.subsingleton

include he in
/-- A module with a frame is resolved by the generators in degree zero. -/
theorem isQuasiIso_sectionsFrame (W : T.left.Opens) : (sectionsFrame e W).IsQuasiIso := by
  let top : (Spec (CommRingCat.of k)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hbot : ∀ {U : (Spec (CommRingCat.of k)).Opens}, U = ⊥ →
      Subsingleton Γ(E, box (𝟙 _) T U W) := fun hU =>
    subsingleton_of_isFrame e he (bot_unique fun x hx => by simpa [hU] using hx.1)
  refine ⟨fun j => j.elim0, fun i => ?_, fun x _ hx => ?_, fun c _ => ?_,
    fun y _ _ => ⟨0, funext fun j => j.elim0⟩, fun s hs => ⟨0, 0, ?_⟩⟩
  · funext U U'
    exact (sub_eq_zero.2 ((resSec_resSec E _ _ _).trans (resSec_resSec E _ _ _).symm)).trans
      Finset.sum_empty.symm
  · have h0 : combination₀ (sectionsFrame e W).gen₀ x top =
        frameMap E e (le_top : box (𝟙 _) T ⊤ W ≤ ⊤) 0 :=
      (congrFun hx top).trans (Finset.sum_eq_zero fun i _ => zero_smul _ _).symm
    exact funext fun i => (bijective_appLE_top W).1
      ((congrFun ((he _ le_top).1 ((combination₀_sectionsFrame e W x top).symm.trans h0)) i).trans
        (map_zero _).symm)
  · obtain ⟨a, ha⟩ := (he (box (𝟙 _) T ⊤ W) le_top).2 (c top)
    choose x hx using fun i => (bijective_appLE_top W).2 (a i)
    refine ⟨x, funext fun j => j.elim0, funext fun U => ?_⟩
    obtain ⟨U, hA⟩ := U
    rcases point_opens U with rfl | rfl
    · exact (hbot rfl).elim _ _
    · exact (combination₀_sectionsFrame e W x _).trans
        ((congrArg (frameMap E e _) (funext hx)).trans ha)
  · funext U U'
    refine Eq.trans ?_ (show _ = _ from
      (congrArg₂ (· + ·) (Finset.sum_empty (f := fun i : Fin 0 => _))
        ((congrArg₂ (· - ·) (map_zero _) (map_zero _)).trans (sub_zero _))).trans (add_zero _)).symm
    obtain ⟨U, hA⟩ := U
    obtain ⟨U', hA'⟩ := U'
    rcases point_opens U with rfl | rfl
    · exact (hbot (bot_inf_eq _)).elim _ _
    rcases point_opens U' with rfl | rfl
    · exact (hbot (inf_bot_eq _)).elim _ _
    have h := hs ⟨⊤, hA⟩ ⟨⊤, hA⟩ ⟨⊤, hA⟩
    have h2 := congrArg (resSec E (B := box (𝟙 _) T (⊤ ⊓ ⊤) W)
      (box_mono (by simp) le_rfl)) h
    simp only [map_add, resSec_resSec] at h2
    have h3 := add_eq_left.1 h2.symm
    change (E.presheaf.map (homOfLE _).op) _ = 0 at h3
    rw [show (homOfLE _).op = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id] at h3
    exact h3

/-- The resolution by the generators in degree zero. -/
def sectionsResolution (V : T.left.affineOpens) : Resolution E V where
  toFrame := sectionsFrame e V.1
  isQuasiIso W h := by
    convert isQuasiIso_sectionsFrame e he W.1
    exact Frame.ext rfl rfl (heq_of_eq (funext fun j => j.elim0))
      (heq_of_eq (funext₂ fun i U => resSec_resSec E _ _ _))
      (heq_of_eq (funext fun j => j.elim0))

include e he in
/-- A module with a frame has resolutions near every point. -/
theorem exists_sectionsResolution (x : T.left) :
    ∃ V : T.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) := by
  obtain ⟨V, hV, hx, -⟩ := Opens.isBasis_iff_nbhd.1 T.left.isBasis_affineOpens
    (show x ∈ (⊤ : T.left.Opens) from trivial)
  exact ⟨⟨V, hV⟩, hx, ⟨sectionsResolution e he _⟩⟩

include he in
/-- An automorphism acts on the determinant by the determinant of its matrix in a frame. -/
theorem detCohomologyMap_eq_scale (ψ : E ≅ E) (N : Matrix (Fin n) (Fin n) Γ(T.left, ⊤))
    (hN : ∀ i, ψ.hom.app ⊤ (e i) = ∑ j, pullFunction (N j i) • e j) (hdet : IsUnit N.det) :
    detCohomologyMap ψ = scale _ N.det := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext (ω : sections E U)
  refine Subtype.ext (funext₂ fun p a => ?_)
  show (mapSections ψ U ω).1 p a = resFun p.2 (resFun le_top N.det) * ω.1 p a
  rw [resFun_resFun, sections_apply (mapSections ψ U ω) p.2 (sectionsResolution e he p.1) a,
    sections_apply ω p.2 (sectionsResolution e he p.1) a, mul_left_comm (resFun _ N.det)]
  refine congrArg (_ * ·) ?_
  show ω.1 p ((sectionsResolution e he p.1).map ψ.symm) = _
  let r : Matrix (Fin n) (Fin n) Γ(T.left, p.1.1) := N.map (resFun le_top)
  have hr : resFun (le_top : p.1.1 ≤ ⊤) N.det = r.det := RingHom.map_det _ _
  refine ω.2.2 p.1 p.2 _ _ _ ⟨r, 0,
    fun i => i.elim0, ⟨Matrix.ext fun i => i.elim0, fun i => ?_, fun i => i.elim0⟩,
    Matrix.ext fun i => i.elim0, rfl, 0, 0, Matrix.ext fun i => i.elim0, hdet.map _, ?_⟩
  · funext A
    let B := box (𝟙 (Spec (.of k))) T A.1 p.1.1
    let m : Γ(E, B) := resSec E (le_top : B ≤ ⊤) (e i)
    refine Eq.trans ?_
      ((congrArg (m + ·) (Finset.sum_empty (f := fun j : Fin 0 => _))).trans (add_zero m)).symm
    show ∑ j, act (r j i) (ψ.inv.app B (resSec E (le_top : B ≤ ⊤) (e j))) = m
    have h : ψ.hom.app B m = ∑ j, act (r j i) (resSec E (le_top : B ≤ ⊤) (e j)) := by
      refine (app_resSec ψ.hom (le_top : B ≤ ⊤) (e i)).trans ?_
      refine (congrArg (resSec E (le_top : B ≤ ⊤)) (hN i)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (E.map_smul (homOfLE (le_top : B ≤ ⊤)) _ _).trans (congrArg (· • _) ?_)
      exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE
        (pullback.snd (𝟙 (Spec (.of k))) T.hom) (box_le_preimage A.1 p.1.1)
        (homOfLE le_top).op) (N j i)).symm
    have hm := ConcreteCategory.congr_hom
      (congrArg (fun φ : E ⟶ E => φ.app B) ψ.hom_inv_id) m
    refine Eq.trans ?_ hm
    show _ = ψ.inv.app B (ψ.hom.app B m)
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun j _ => (app_act ψ.inv _ _).symm
  · rw [hr]
    simp [coneBlock, sectionsResolution, Resolution.map, Frame.map, finSumFinEquiv, Fin.addCases]
    exact congrArg Matrix.det (Matrix.ext fun i j => rfl)

end AlgebraicGeometry.DetCohomology.PointCurve
