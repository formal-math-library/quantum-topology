import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Natural

/-!
# Pulling back sections of the determinant line

Transitions of frames pull back to transitions along a map of bases. If resolutions exist near
every point and pull back to resolutions, a section of `D(E)` over `U` has a unique pullback over
the inverse image of `U`, given by its values at resolutions.

## Main statements

* `AlgebraicGeometry.DetCohomology.IsTransition.pullback`.
* `AlgebraicGeometry.DetCohomology.existsUnique_isPullbackSection`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (Total f S).Modules} (φ : S' ⟶ S)

section Frames

variable {V W : S.left.Opens} {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V)

/-- The pullback of a linear combination of sections on a box. -/
theorem pullbackSectionHom_sum_act {U : X.Opens} {n : ℕ} (x : Fin n → Γ(S.left, V))
    (m : Fin n → Γ(E, box f S U V)) :
    pullbackSectionHom φ E h (∑ i, act (x i) (m i)) =
      ∑ i, act (φ.left.appLE V V' h (x i)) (pullbackSectionHom φ E h (m i)) := by
  simp only [map_sum, act_eq_smul, pullbackSectionHom_smul]

/-- A transition of frames pulls back to a transition of the pullbacks. -/
theorem IsTransition.pullback {a b : Frame E V} {δ : Γ(S.left, V)} (hd : IsTransition a b δ) :
    IsTransition (a.pullback φ h) (b.pullback φ h) (φ.left.appLE V V' h δ) := by
  obtain ⟨f₀, f₁, t, ⟨hc, h₀, h₁⟩, -, e, u, v, huv, hδ, hdet⟩ := hd
  let r := (φ.left.appLE V V' h).hom
  refine ⟨f₀.map r, f₁.map r, fun i U => pullbackSection φ h (t i U), ⟨?_, ?_, ?_⟩,
    Matrix.map_mul.symm.trans ((congrArg (·.map r) hc).trans Matrix.map_mul),
    e, u.map r, v.map r, ?_, hδ.map r, ?_⟩
  · exact Matrix.map_mul.symm.trans ((congrArg (·.map r) hc).trans Matrix.map_mul)
  · intro i
    funext U
    have e₀ := congrArg (pullbackSectionHom φ E h) (congrFun (h₀ i) U)
    simp only [combination₀, Pi.add_apply, map_add, pullbackSectionHom_sum_act] at e₀
    exact e₀
  · intro i
    funext U U'
    have e₁ := congrArg (pullbackSectionHom φ E h) (congrFun (congrFun (h₁ i) U) U')
    simp only [combination₁, differential, Pi.add_apply, map_add, map_sub,
      pullbackSectionHom_sum_act] at e₁
    refine e₁.trans (congrArg₂ (· + ·) rfl (congrArg₂ (· - ·) ?_ ?_))
    · exact (pullbackSectionHom_resSec φ E (inf_le_right : U.1 ⊓ U'.1 ≤ U'.1) h (t i U')).symm
    · exact (pullbackSectionHom_resSec φ E (inf_le_left : U.1 ⊓ U'.1 ≤ U.1) h (t i U)).symm
  · have := congrArg (·.map r) huv
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul] at this
    exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
  · show r δ = _
    rw [hdet, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
    congr 2
    simp only [coneBlock, RingHom.mapMatrix_apply, Frame.pullback]
    rw [← Matrix.submatrix_map, fromBlocks_map]
    rfl

/-- Restricting a frame and pulling back is pulling back. -/
theorem Frame.restrict_pullback (hW : W ≤ V) (h' : V' ≤ φ.left ⁻¹ᵁ W) (a : Frame E V) :
    (a.restrict hW).pullback φ h' = a.pullback φ (h'.trans (φ.left.preimage_mono hW)) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun i j => ?_))
    (heq_of_eq (funext fun i => funext fun U => ?_))
    (heq_of_eq (funext fun j => funext₂ fun U U' => ?_))
  · exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE φ.left h' (homOfLE hW).op) (a.d i j)
  · exact Scheme.Modules.pullbackSection_res E (box_le_preimage_totalMap φ _ h') _ _
  · exact Scheme.Modules.pullbackSection_res E (box_le_preimage_totalMap φ _ h') _ _

end Frames

variable {U : S.left.Opens}
  (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)

/-- Transition scalars pull back to transition scalars. -/
theorem appLE_transition {V : S.left.affineOpens} (a b : Resolution E V)
    {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    φ.left.appLE V.1 V'.1 h (transition a.res b.res) =
      transition (hp V a V' h).res (hp V b V' h).res := by
  cases subsingleton_or_nontrivial Γ(S.left, V.1)
  · have : Subsingleton Γ(S'.left, V'.1) := subsingleton_of_zero_eq_one (by
      rw [← map_zero (φ.left.appLE V.1 V'.1 h).hom, ← map_one (φ.left.appLE V.1 V'.1 h).hom,
        Subsingleton.elim (0 : Γ(S.left, V.1)) 1])
    exact Subsingleton.elim _ _
  · exact eq_transition_of_isTransition _ _
      ((isTransition_transition a.isQuasiIso_self b.isQuasiIso_self).pullback φ h)

/-- The value that a section over `V` prescribes at a resolution of the pullback over `W`. -/
def pullbackValue (ω : sections E U) {V : S.left.affineOpens} (hV : V.1 ≤ U)
    {W : S'.left.affineOpens} (h : W.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W) : Γ(S'.left, W.1) :=
  transition (a.pullback φ (hp V a) W h).res b.res * φ.left.appLE V.1 W.1 h (ω.1 ⟨V, hV⟩ a)

variable (ω : sections E U)

/-- The prescribed values do not depend on the resolution downstairs. -/
theorem pullbackValue_eq {V : S.left.affineOpens} (hV : V.1 ≤ U) {W : S'.left.affineOpens}
    (h : W.1 ≤ φ.left ⁻¹ᵁ V.1) (a a' : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W) :
    pullbackValue φ hp ω hV h a b = pullbackValue φ hp ω hV h a' b := by
  rw [pullbackValue, pullbackValue, sections_apply ω hV a a', map_mul, appLE_transition φ hp,
    ← transition_mul (a.pullback φ (hp V a) W h).res (a'.pullback φ (hp V a') W h).res b.res]
  show _ * _ * _ = _ * (transition (a.pullback φ (hp V a) W h).res
    (a'.pullback φ (hp V a') W h).res * _)
  ring

/-- The prescribed values do not change on a smaller open downstairs. -/
theorem pullbackValue_restrict {V V₁ : S.left.affineOpens} (hV : V.1 ≤ U) (hV₁ : V₁.1 ≤ V.1)
    {W : S'.left.affineOpens} (h : W.1 ≤ φ.left ⁻¹ᵁ V₁.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W) :
    pullbackValue φ hp ω (hV₁.trans hV) h (a.restrict hV₁) b =
      pullbackValue φ hp ω hV (h.trans (φ.left.preimage_mono hV₁)) a b := by
  have e : (a.restrict hV₁).pullback φ (hp V₁ _) W h =
      a.pullback φ (hp V a) W (h.trans (φ.left.preimage_mono hV₁)) := by
    simp only [Resolution.pullback, Resolution.restrict, Resolution.mk.injEq]
    exact Frame.restrict_pullback φ hV₁ h a.toFrame
  rw [pullbackValue, pullbackValue, e, ← ω.2.1 V V₁ hV hV₁ a]
  refine congrArg (_ * ·) ?_
  exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE φ.left h (homOfLE hV₁).op) _

/-- The prescribed values restrict to the prescribed values. -/
theorem resFun_pullbackValue {V : S.left.affineOpens} (hV : V.1 ≤ U) {W W₁ : S'.left.affineOpens}
    (h : W.1 ≤ φ.left ⁻¹ᵁ V.1) (hW : W₁.1 ≤ W.1) (a : Resolution E V)
    (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W) :
    resFun hW (pullbackValue φ hp ω hV h a b) =
      pullbackValue φ hp ω hV (hW.trans h) a (b.restrict hW) := by
  have e : (a.pullback φ (hp V a) W h).restrict hW = a.pullback φ (hp V a) W₁ (hW.trans h) := by
    simp only [Resolution.pullback, Resolution.restrict, Resolution.mk.injEq]
    exact Frame.pullback_restrict φ a.toFrame h hW
  rw [pullbackValue, map_mul, resFun_transition, e, pullbackValue]
  refine congrArg (_ * ·) ?_
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map φ.left h (homOfLE hW).op) _

variable (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))

include hE in
/-- Near a point of an open over `U` there is a resolution downstairs. -/
theorem exists_resolution_nhds_map (O : S'.left.Opens) {x : S'.left} (hx : x ∈ O)
    (hU : φ.left x ∈ U) :
    ∃ (W : S'.left.affineOpens) (V : S.left.affineOpens), x ∈ W.1 ∧ W.1 ≤ O ∧ V.1 ≤ U ∧
      W.1 ≤ φ.left ⁻¹ᵁ V.1 ∧ Nonempty (Resolution E V) := by
  obtain ⟨V₀, hV₀, ⟨a⟩⟩ := hE (φ.left x)
  obtain ⟨V, hV, hxV, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show φ.left x ∈ U ⊓ V₀.1 from ⟨hU, hV₀⟩)
  obtain ⟨W, hW, hxW, hle'⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
    (show x ∈ O ⊓ φ.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
  exact ⟨⟨W, hW⟩, ⟨V, hV⟩, hxW, hle'.trans inf_le_left, hle.trans inf_le_left,
    hle'.trans inf_le_right, ⟨a.restrict (V := V₀) (W := ⟨V, hV⟩) (hle.trans inf_le_right)⟩⟩

include hp hE in
/-- A section of the determinant line has a unique pullback. -/
theorem existsUnique_isPullbackSection : ∃! η, IsPullbackSection φ ω η := by
  let O : TopCat.Sheaf CommRingCat.{u} S'.left := ⟨S'.left.presheaf, S'.left.IsSheaf⟩
  let Idx (W : S'.left.Opens) := {p : S'.left.affineOpens × S.left.affineOpens //
    p.1.1 ≤ W ∧ p.2.1 ≤ U ∧ p.1.1 ≤ φ.left ⁻¹ᵁ p.2.1 ∧ Nonempty (Resolution E p.2)}
  have cover : ∀ W : S'.left.Opens, W ≤ φ.left ⁻¹ᵁ U → W ≤ ⨆ p : Idx W, p.1.1.1 :=
    fun W hW x hx => by
      obtain ⟨W', V, hxW, hW', hV, hle, ha⟩ := exists_resolution_nhds_map φ hE W hx (hW hx)
      exact Opens.mem_iSup.2 ⟨⟨(W', V), hW', hV, hle, ha⟩, hxW⟩
  have local_eq : ∀ (W : S'.left.Opens), W ≤ φ.left ⁻¹ᵁ U → ∀ x y : Γ(S'.left, W),
      (∀ p : Idx W, resFun p.2.1 x = resFun p.2.1 y) → x = y := fun W hW x y h =>
    O.eq_of_locally_eq' (fun p : Idx W => p.1.1.1) W (fun p => homOfLE p.2.1) (cover W hW) x y h
  have indep : ∀ (W : S'.left.affineOpens) (V V₂ : S.left.affineOpens) (hV : V.1 ≤ U)
      (hV₂ : V₂.1 ≤ U) (h : W.1 ≤ φ.left ⁻¹ᵁ V.1) (h₂ : W.1 ≤ φ.left ⁻¹ᵁ V₂.1)
      (a : Resolution E V) (a₂ : Resolution E V₂)
      (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W),
      pullbackValue φ hp ω hV h a b = pullbackValue φ hp ω hV₂ h₂ a₂ b := by
    intro W V V₂ hV hV₂ h h₂ a a₂ b
    refine local_eq W.1 (h.trans (φ.left.preimage_mono hV)) _ _ fun p => ?_
    refine O.eq_of_locally_eq'
      (fun q : {q : S'.left.affineOpens // q.1 ≤ p.1.1.1 ∧ ∃ V₃ : S.left.affineOpens,
        V₃.1 ≤ V.1 ∧ V₃.1 ≤ V₂.1 ∧ q.1 ≤ φ.left ⁻¹ᵁ V₃.1} => q.1.1) _
      (fun q => homOfLE q.2.1) (fun y hy => ?_) _ _ fun q => ?_
    · obtain ⟨V₃, hV₃, hyV₃, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
        (show φ.left y ∈ V.1 ⊓ V₂.1 from ⟨h (p.2.1 hy), h₂ (p.2.1 hy)⟩)
      obtain ⟨Q, hQ, hyQ, hQle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
        (show y ∈ p.1.1.1 ⊓ φ.left ⁻¹ᵁ V₃ from ⟨hy, hyV₃⟩)
      exact Opens.mem_iSup.2 ⟨⟨⟨Q, hQ⟩, hQle.trans inf_le_left, ⟨V₃, hV₃⟩,
        hle.trans inf_le_left, hle.trans inf_le_right, hQle.trans inf_le_right⟩, hyQ⟩
    · obtain ⟨V₃, hle, hle₂, hQ⟩ := q.2.2
      show resFun q.2.1 (resFun p.2.1 _) = resFun q.2.1 (resFun p.2.1 _)
      rw [resFun_resFun, resFun_resFun, resFun_pullbackValue, resFun_pullbackValue,
        ← pullbackValue_restrict φ hp ω hV hle hQ a, ← pullbackValue_restrict φ hp ω hV₂ hle₂ hQ a₂]
      exact pullbackValue_eq φ hp ω _ hQ _ _ _
  have glue : ∀ (W : {W : S'.left.affineOpens // W.1 ≤ φ.left ⁻¹ᵁ U})
      (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) W.1),
      ∃ g : Γ(S'.left, W.1.1), ∀ (W' : S'.left.affineOpens) (hW : W'.1 ≤ W.1.1)
        (V : S.left.affineOpens) (hV : V.1 ≤ U) (h : W'.1 ≤ φ.left ⁻¹ᵁ V.1) (a : Resolution E V),
        resFun hW g = pullbackValue φ hp ω hV h a (b.restrict hW) := by
    intro W b
    choose a _ using fun p : Idx W.1.1 => exists_true_iff_nonempty.2 p.2.2.2.2
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun p : Idx W.1.1 => p.1.1.1) W.1.1
      (fun p => homOfLE p.2.1) (cover _ W.2)
      (fun p => pullbackValue φ hp ω p.2.2.1 p.2.2.2.1 (a p) (b.restrict p.2.1)) (by
        intro p q
        refine local_eq _ (inf_le_left.trans (p.2.1.trans W.2)) _ _ fun r => ?_
        have hrp : r.1.1.1 ≤ p.1.1.1 := r.2.1.trans inf_le_left
        have hrq : r.1.1.1 ≤ q.1.1.1 := r.2.1.trans inf_le_right
        refine (resFun_resFun (inf_le_left : p.1.1.1 ⊓ q.1.1.1 ≤ p.1.1.1) r.2.1 _).trans ?_
        refine Eq.trans ?_
          (resFun_resFun (inf_le_right : p.1.1.1 ⊓ q.1.1.1 ≤ q.1.1.1) r.2.1 _).symm
        rw [resFun_pullbackValue φ hp ω _ _ hrp, resFun_pullbackValue φ hp ω _ _ hrq,
          Resolution.restrict_restrict, Resolution.restrict_restrict]
        exact indep _ _ _ _ _ _ _ _ _ _)
    refine ⟨g, fun W' hW V hV h a' => local_eq _ (hW.trans W.2) _ _ fun p => ?_⟩
    have hg' := hg ⟨p.1, p.2.1.trans hW, p.2.2⟩
    rw [resFun_resFun, resFun_pullbackValue φ hp ω hV h p.2.1, Resolution.restrict_restrict]
    exact hg'.trans (indep _ _ _ _ _ _ _ _ _ _)
  choose g hg using glue
  have hsec : IsSection ((Scheme.Modules.pullback (totalMap f φ)).obj E) g := by
    refine ⟨fun W W' hW h b => local_eq _ (h.trans hW) _ _ fun p => ?_,
      fun W hW b b' δ hd => local_eq _ hW _ _ fun p => ?_⟩ <;>
    obtain ⟨a⟩ := p.2.2.2.2
    · rw [resFun_resFun, hg ⟨W, hW⟩ b p.1.1 (p.2.1.trans h) p.1.2 p.2.2.1 p.2.2.2.1 a,
        hg ⟨W', h.trans hW⟩ (b.restrict h) p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.1 a,
        Resolution.restrict_restrict]
    · rw [map_mul, hg ⟨W, hW⟩ b p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.1 a,
        hg ⟨W, hW⟩ b' p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.1 a, pullbackValue, pullbackValue,
        eq_transition_of_isTransition (b.restrict p.2.1).isQuasiIso_self
          (b'.restrict p.2.1).isQuasiIso_self (hd.restrict p.2.1),
        ← transition_mul (a.pullback φ (hp _ a) p.1.1 p.2.2.2.1).res (b.restrict p.2.1).res
          (b'.restrict p.2.1).res]
      ring
  refine ⟨⟨g, hsec⟩, fun V hV V' h a b δ hd => ?_, fun η hη => Subtype.ext (funext₂ fun W b => ?_)⟩
  · have e := hg ⟨V', h.trans (φ.left.preimage_mono hV)⟩ b V' le_rfl V hV h a
    rw [Resolution.restrict_self, pullbackValue] at e
    refine Eq.trans ?_ (e.trans (congrArg (· * _) ?_))
    · exact (DFunLike.congr_fun
        (congrArg ConcreteCategory.hom (S'.left.presheaf.map_id _)) _).symm
    · exact (eq_transition_of_isTransition (hp V a V' h) b.isQuasiIso_self hd).symm
  · refine local_eq _ W.2 _ _ fun p => ?_
    obtain ⟨a⟩ := p.2.2.2.2
    rw [η.2.1 W.1 p.1.1 W.2 p.2.1 b, hg W b p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.1 a,
      sections_apply η (p.2.1.trans W.2) (a.pullback φ (hp _ a) p.1.1 p.2.2.2.1)
        (b.restrict p.2.1), IsPullbackSection.apply φ hη p.2.2.1 p.2.2.2.1 a _ rfl]
    rfl

end AlgebraicGeometry.DetCohomology
