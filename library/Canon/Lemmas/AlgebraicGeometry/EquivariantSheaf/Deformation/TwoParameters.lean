/-
The thickening of modules with two parameters.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Compose
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Restriction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatCover

/-!
# The thickening of modules with two parameters

Let functions `η₁`, `η₂` of one weight on `W` be such that dividing out each is a principal
thickening and that, divided out by `η₁`, the second becomes the parameter of a principal
thickening of `A`.  Then the modules on `W` are a thickening of those on `A` with two actions.  An
affine morphism into `W` of a principal thickening of `A` which carries `η₁`, `η₂` to multiples
`a η`, `b η` of its parameter restricts to it, with the twists combined by `a` and `b`.

## Main definitions

* `IsPrincipalThickening.pairThickening`, `IsPrincipalThickening.pairFreeCover`
* `IsPrincipalThickening.pairRestriction`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule CategoryTheory.Limits
open DirectSum LaurentCoaction TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P]

namespace IsPrincipalThickening

variable {W W₁ W₂ A : GradedRingDiagram P} {m : ℤ}
  {app₁ : ∀ U, W.ring U →ₐ[ℂ] W₁.ring U} {η₁ : ∀ U, W.ring U}
  {app₂ : ∀ U, W.ring U →ₐ[ℂ] W₂.ring U} {η₂ : ∀ U, W.ring U}
  {app : ∀ U, W₁.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W₁.ring U}
  (h₁ : IsPrincipalThickening app₁ η₁ m) (h₂ : IsPrincipalThickening app₂ η₂ m)
  (h : IsPrincipalThickening app η m) (hη : ∀ U, app₁ U (η₂ U) = η U)

include hη in
theorem siteFunctor_map_actHom_snd (B : W.Site) :
    h₁.comorphism.siteFunctor.map (h₂.actHom B) =
      (h.actHom (h₁.comorphism.siteFunctor.obj B) :
        h₁.comorphism.siteFunctor.obj ((Site.shiftWeight m).obj B) ⟶
          h₁.comorphism.siteFunctor.obj B) :=
  Subtype.ext (hη B.pos)

include hη in
/-- The second action restricts to that of the middle thickening. -/
theorem pairAct_restrict (X : W₁.Modules) :
    h₁.moduleThickening.twistIso.hom.app X ≫
      h₁.moduleThickening.i.map ((Iso.refl (W₁.twist m)).hom.app X ≫ h.moduleThickening.ε.app X) =
      h₂.actNatTrans.app (h₁.moduleThickening.i.obj X) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => by
    refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
    exact congrArg X.obj.map (siteFunctor_map_actHom_snd h₁ h₂ h hη B).symm

/-- **The thickening of modules with two parameters.** -/
def pairThickening : SquareZeroThickening A.Modules W.Modules :=
  h₁.moduleThickening.compose h.moduleThickening h₂.actNatTrans (Iso.refl _)
    (pairAct_restrict h₁ h₂ h hη)

include hη in
open scoped Classical in
/-- A module on whose sums of weights relations between the parameters are trivial is flat. -/
theorem isFlat_pair_of_tot {M : W.Modules}
    (hM : ∀ U (z z' : Tot M U), η₁ U • z + η₂ U • z' = 0 →
      (∃ u u', η₁ U • u + η₂ U • u' = z) ∧ ∃ u u', η₁ U • u + η₂ U • u' = z') :
    (pairThickening h₁ h₂ h hη).IsFlat M := by
  refine SquareZeroThickening.isFlat_compose _ _ _ _ _ fun S y y' hy => ?_
  let r := (SquareZeroThickening.composeUnit h₁.moduleThickening h.moduleThickening).app M
  have e₁ : h₁.actNatTrans.app M ≫ r = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁.actNatTrans_redUnit M)).trans
      zero_comp)
  have e₂ : h₂.actNatTrans.app M ≫ r = 0 :=
    SquareZeroThickening.δ_comp_composeUnit h₁.moduleThickening h.moduleThickening h₂.actNatTrans
      (Iso.refl _) (pairAct_restrict h₁ h₂ h hη) M
  have hkill (B : W.Site) (u u' : Tot M B.pos) (v : M.obj.obj B)
      (hv : η₁ B.pos • u + η₂ B.pos • u' = totOf M B.pos B.wt v) : r.hom.app B v = 0 := by
    have := congrArg (DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) B.wt) hv
    rw [map_add, h₁.component_eta_smul M B u, h₂.component_eta_smul M B u'] at this
    rw [show v = _ from (DirectSum.component.lof_self ℂ
      (M := fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) B.wt v).symm.trans this.symm]
    exact (map_add (r.hom.app B).hom _ _).trans ((congrArg₂ (· + ·)
      (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) e₁) _)
      (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) e₂) _)).trans (add_zero 0))
  have hrel (B : W.Site) (x : S.obj.obj B) :
      η₁ B.pos • totOf M B.pos (B.wt - m) (y.hom.app B x) +
        η₂ B.pos • totOf M B.pos (B.wt - m) (y'.hom.app B x) = 0 := by
    have hw : B.wt - m + m = B.wt := by omega
    refine (congrArg₂ (· + ·) (smul_totOf hw (h₁.mem_piece B.pos) _)
      (smul_totOf hw (h₂.mem_piece B.pos) _)).trans ((map_add _ _ _).symm.trans ?_)
    exact (congrArg (totOf M B.pos B.wt)
      (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) hy) x)).trans (map_zero _)
  constructor <;>
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
      (LinearMap.ext fun x => ?_)))
  · obtain ⟨u, u', hu⟩ := (hM _ _ _ (hrel B x)).1
    exact hkill ((Site.shiftWeight m).obj B) u u' _ hu
  · obtain ⟨u, u', hu⟩ := (hM _ _ _ (hrel B x)).2
    exact hkill ((Site.shiftWeight m).obj B) u u' _ hu

/-- Free modules are flat for both parameters. -/
theorem isFlat_pair_freeCover
    (hann : ∀ U (f g : W.ring U), f * η₁ U + g * η₂ U = 0 →
      (∃ a b, a * η₁ U + b * η₂ U = f) ∧ ∃ a b, a * η₁ U + b * η₂ U = g)
    (M : W.Modules) : (pairThickening h₁ h₂ h hη).IsFlat ((freeCover ℂ W.Site).obj M) := by
  refine isFlat_pair_of_tot h₁ h₂ h hη fun U z z' hz => ?_
  have := free_tot_freeCover M U
  let b := Module.Free.chooseBasis (W.ring U) (Tot ((freeCover ℂ W.Site).obj M) U)
  have hc (i) := hann U (b.repr z i) (b.repr z' i) (by
    have := congrArg (fun c => c i) (congrArg b.repr hz)
    simpa [mul_comm] using this)
  choose p q hpq using fun i => (hc i).1
  choose p' q' hpq' using fun i => (hc i).2
  constructor
  · refine ⟨∑ i ∈ (b.repr z).support, p i • b i, ∑ i ∈ (b.repr z).support, q i • b i, ?_⟩
    conv_rhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, ← add_smul, mul_comm,
      mul_comm (η₂ U), hpq]
  · refine ⟨∑ i ∈ (b.repr z').support, p' i • b i, ∑ i ∈ (b.repr z').support, q' i • b i, ?_⟩
    conv_rhs => rw [← b.linearCombination_repr z', Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, ← add_smul, mul_comm,
      mul_comm (η₂ U), hpq']

/-- **The free cover for both parameters.** -/
def pairFreeCover (hann : ∀ U (f g : W.ring U), f * η₁ U + g * η₂ U = 0 →
      (∃ a b, a * η₁ U + b * η₂ U = f) ∧ ∃ a b, a * η₁ U + b * η₂ U = g) :
    (pairThickening h₁ h₂ h hη).Cover where
  F := freeCover ℂ W.Site
  η := freeCounit ℂ W.Site
  epi := epi_freeCounit_app
  isFlat := isFlat_pair_freeCover h₁ h₂ h hη hann

/-! ### Restriction to one parameter -/

/-- An affine morphism on the same opens. -/
def sameOpens {Y : GradedRingDiagram P} (π : ∀ U, W.ring U →ₐ[ℂ] Y.ring U)
    (hnat : ∀ {U V : P} (h : U ≤ V) (f : W.ring U), Y.res h (π U f) = π V (W.res h f))
    (hpiece : ∀ {U : P} {f : W.ring U} {d : ℤ}, f ∈ W.piece U d → π U f ∈ Y.piece U d) :
    Comorphism W Y where
  base U := U
  base_monotone := monotone_id
  app := π
  natural h f := hnat h f
  app_mem_piece hf := hpiece hf

variable {We : GradedRingDiagram P} {appe : ∀ U, We.ring U →ₐ[ℂ] A.ring U}
  {ηe : ∀ U, We.ring U} (he : IsPrincipalThickening appe ηe m)
  (π : ∀ U, W.ring U →ₐ[ℂ] We.ring U)
  (hnat : ∀ {U V : P} (h : U ≤ V) (f : W.ring U), We.res h (π U f) = π V (W.res h f))
  (hpiece : ∀ {U : P} {f : W.ring U} {d : ℤ}, f ∈ W.piece U d → π U f ∈ We.piece U d)
  (hred : ∀ U f, appe U (π U f) = app U (app₁ U f))

include hη hred in
/-- On the special fibre the restriction is the inclusion. -/
def pairRestrictionIncl :
    he.moduleThickening.i ⋙ (sameOpens π hnat hpiece).directImage ≅
      (pairThickening h₁ h₂ h hη).i :=
  NatIso.ofComponents
    (fun N => ObjectProperty.isoMk _ (NatIso.ofComponents (fun B => Iso.refl _) fun {B B'} f => by
      show N.obj.map (he.comorphism.siteFunctor.map
          ((sameOpens π hnat hpiece).siteFunctor.map f)) ≫ 𝟙 _ =
        𝟙 _ ≫ N.obj.map (h.comorphism.siteFunctor.map (h₁.comorphism.siteFunctor.map f))
      rw [Category.comp_id, Category.id_comp]
      exact congrArg N.obj.map (Subtype.ext (hred B'.pos f.1))))
    fun _ => rfl

/-- **Restriction along a morphism which makes the parameters `a η` and `b η`.** -/
def pairRestriction (a b : ℂ) (ha : ∀ U, π U (η₁ U) = a • ηe U)
    (hb : ∀ U, π U (η₂ U) = b • ηe U) :
    SquareZeroThickening.Restriction (pairThickening h₁ h₂ h hη) he.moduleThickening where
  R := (sameOpens π hnat hpiece).directImage
  incl := pairRestrictionIncl h₁ h₂ h hη he π hnat hpiece hred
  twist' :=
    { app := fun X => biprod.desc (a • ((sameOpens π hnat hpiece).twistImage m).hom.app X)
        (b • ((sameOpens π hnat hpiece).twistImage m).hom.app X)
      naturality := fun X Y φ => by
        have hn := ((sameOpens π hnat hpiece).twistImage m).hom.naturality φ
        simp only [Functor.comp_map] at hn
        show biprod.map _ _ ≫ _ = biprod.desc _ _ ≫ _
        refine biprod.hom_ext' _ _ ?_ ?_
        · exact (biprod.inl_map_assoc _ _ _).trans ((congrArg (_ ≫ ·) (biprod.inl_desc _ _)).trans
            ((Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (a • ·) hn).trans
              ((Linear.smul_comp _ _ _ _ _ _).symm.trans (biprod.inl_desc_assoc _ _ _).symm))))
        · exact (biprod.inr_map_assoc _ _ _).trans ((congrArg (_ ≫ ·) (biprod.inr_desc _ _)).trans
            ((Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (b • ·) hn).trans
              ((Linear.smul_comp _ _ _ _ _ _).symm.trans (biprod.inr_desc_assoc _ _ _).symm)))) }
  twist :=
    { app := fun N => biprod.desc (a • 𝟙 ((A.twist m).obj N)) (b • 𝟙 ((A.twist m).obj N))
      naturality := fun N N' φ => by
        show biprod.map _ _ ≫ _ = biprod.desc _ _ ≫ _
        refine biprod.hom_ext' _ _ ?_ ?_
        · exact (biprod.inl_map_assoc _ _ _).trans ((congrArg (_ ≫ ·) (biprod.inl_desc _ _)).trans
            ((Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (a • ·)
              ((Category.comp_id _).trans (Category.id_comp ((A.twist m).map φ)).symm)).trans
              ((Linear.smul_comp _ _ _ _ _ _).symm.trans (biprod.inl_desc_assoc _ _ _).symm))))
        · exact (biprod.inr_map_assoc _ _ _).trans ((congrArg (_ ≫ ·) (biprod.inr_desc _ _)).trans
            ((Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (b • ·)
              ((Category.comp_id _).trans (Category.id_comp ((A.twist m).map φ)).symm)).trans
              ((Linear.smul_comp _ _ _ _ _ _).symm.trans (biprod.inr_desc_assoc _ _ _).symm)))) }
  map_ε X := by
    have key {c : ℂ} {η₀ : ∀ U, W.ring U} {W₀ : GradedRingDiagram P}
        {app₀ : ∀ U, W.ring U →ₐ[ℂ] W₀.ring U} (h₀ : IsPrincipalThickening app₀ η₀ m)
        (hc : ∀ U, π U (η₀ U) = c • ηe U) :
        (c • ((sameOpens π hnat hpiece).twistImage m).hom.app X) ≫
            (sameOpens π hnat hpiece).directImage.map (he.actNatTrans.app X) =
          h₀.actNatTrans.app ((sameOpens π hnat hpiece).directImage.obj X) :=
      (Linear.smul_comp _ _ _ _ _ _).trans <| ObjectProperty.hom_ext _ <| NatTrans.ext <|
        funext fun B => by
          refine Eq.trans ?_ (congrArg X.obj.map (Subtype.ext (hc B.pos) :
            (sameOpens π hnat hpiece).siteFunctor.map (h₀.actHom B) =
              c • (he.actHom ((sameOpens π hnat hpiece).siteFunctor.obj B)))).symm
          have hl := X.property c (he.actHom ((sameOpens π hnat hpiece).siteFunctor.obj B)) 0
          rw [add_zero, show X.obj.map (0 : (Site.shiftWeight m).obj
              ((sameOpens π hnat hpiece).siteFunctor.obj B) ⟶
              (sameOpens π hnat hpiece).siteFunctor.obj B) = 0 by
            have h0 := X.property (1 : ℂ) (0 : (Site.shiftWeight m).obj
              ((sameOpens π hnat hpiece).siteFunctor.obj B) ⟶
              (sameOpens π hnat hpiece).siteFunctor.obj B) 0
            rw [one_smul, one_smul, add_zero] at h0
            exact left_eq_add.1 h0, add_zero] at hl
          refine Eq.trans ?_ hl.symm
          show c • (𝟙 _ ≫ X.obj.map (he.actHom _)) = c • X.obj.map (he.actHom _)
          rw [Category.id_comp]
    show biprod.desc _ _ ≫ _ = biprod.desc _ _
    refine biprod.hom_ext' _ _ ?_ ?_
    · exact (biprod.inl_desc_assoc _ _ _).trans ((key h₁ ha).trans (biprod.inl_desc _ _).symm)
    · exact (biprod.inr_desc_assoc _ _ _).trans ((key h₂ hb).trans (biprod.inr_desc _ _).symm)
  twist_comp N := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · refine (biprod.inl_map_assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (biprod.inl_desc_assoc _ _ _)).trans (Eq.trans ?_
          (SquareZeroThickening.inl_compose_twistIso_hom h₁.moduleThickening h.moduleThickening
            h₂.actNatTrans (Iso.refl _) (pairAct_restrict h₁ h₂ h hη) _).symm))
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ (h.moduleThickening.i ⋙
        h₁.moduleThickening.i).map t) (biprod.inl_desc _ _).symm)
      exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B =>
        ModuleCat.hom_ext (LinearMap.ext fun x => rfl)))
    · refine (biprod.inr_map_assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (biprod.inr_desc_assoc _ _ _)).trans (Eq.trans ?_
          (SquareZeroThickening.inr_compose_twistIso_hom h₁.moduleThickening h.moduleThickening
            h₂.actNatTrans (Iso.refl _) (pairAct_restrict h₁ h₂ h hη) _).symm))
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ (h.moduleThickening.i ⋙
        h₁.moduleThickening.i).map t) (biprod.inr_desc _ _).symm)
      exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B =>
        ModuleCat.hom_ext (LinearMap.ext fun x => rfl)))

end IsPrincipalThickening

end AlgebraicGeometry.GradedRingDiagram

end
