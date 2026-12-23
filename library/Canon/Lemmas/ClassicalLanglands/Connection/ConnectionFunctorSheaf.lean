import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctor
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionTorsor
import Canon.Lemmas.ClassicalLanglands.Connection.OpenCoverFunctions
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiCovers
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker

/-!
# The connections on the pullbacks of a bundle form a Zariski sheaf

Commuting derivatives along the lifted invariant frame on `A × T` are determined by their pullbacks
to an open cover of `T`, and compatible ones glue: their values on the generators are functions,
which glue, and the rule for a change of generator and the vanishing of the commutators are local.

## Main results

* `ClassicalLanglands.FrameDerivative.eq_of_isPullbackDerivative_cover`: uniqueness.
* `ClassicalLanglands.FrameDerivative.exists_glue`: gluing.
* `ClassicalLanglands.isSheaf_connectionFunctor`: the sheaf property.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- Derivatives horizontal to commuting ones on an open cover commute. -/
theorem derivative_comm_of_cover {X : Scheme.{u}} {N : X.Modules} (hN : N.IsInvertible)
    {κ : Type u} {X' : κ → Scheme.{u}} (g : ∀ l, X' l ⟶ X) [∀ l, IsOpenImmersion (g l)]
    (hcov : ⨆ l, (g l).opensRange = ⊤) {N' : ∀ l, (X' l).Modules}
    (φ : ∀ l, N ⟶ (pushforward (g l)).obj (N' l))
    [∀ l, IsIso (((pullbackPushforwardAdjunction (g l)).homEquiv N (N' l)).symm (φ l))]
    {D₁ D₂ : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)} (hD : ∀ W r, D₁ W (D₂ W r) = D₂ W (D₁ W r))
    {a b : ∀ W : X.Opens, Γ(N, W) →+ Γ(N, W)} (ha : IsDerivativeAlong D₁ N a)
    (hb : IsDerivativeAlong D₂ N b)
    {a' b' : ∀ (l : κ) (W : (X' l).Opens), Γ(N' l, W) →+ Γ(N' l, W)}
    (hha : ∀ l W s, pushApp (g l) (φ l) W (a W s) = a' l _ (pushApp (g l) (φ l) W s))
    (hhb : ∀ l W s, pushApp (g l) (φ l) W (b W s) = b' l _ (pushApp (g l) (φ l) W s))
    (hab : ∀ l W s, a' l W (b' l W s) = b' l W (a' l W s)) (W : X.Opens) (s : Γ(N, W)) :
    a W (b W s) = b W (a W s) := by
  obtain ⟨f, hf⟩ := ha.exists_comm_eq hN hb hD
  have hf₀ : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op f = 0 := fun x => by
    obtain ⟨U, hxU, e, he⟩ := hN.exists_isGenerator x
    refine ⟨U, hxU, eq_of_app_eq_of_iSup_opensRange g hcov fun l => ?_⟩
    refine ((isGenerator_app_of_adjoint_isIso (g l) (φ l) hN he) _ le_rfl).1 ?_
    dsimp only
    rw [map_zero, zero_smul, res_self, ← app_smul_pushforward, ← hf, map_sub, hha, hhb, hhb, hha,
      hab, sub_self]
  choose V hxV hV using hf₀
  have hf0 : f = 0 := TopCat.Sheaf.eq_of_locally_eq' X.sheaf V ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩) _ _ fun x => (hV x).trans (map_zero _).symm
  have h := hf W s
  rwa [hf0, map_zero, zero_smul, sub_eq_zero] at h

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B T : Over (Spec (CommRingCat.of k))}

/-- The products of `A` with the members of an open cover cover the product. -/
theorem iSup_opensRange_whiskerLeft {κ : Type u} {V : κ → Over (Spec (CommRingCat.of k))}
    (g : ∀ l, V l ⟶ T) [∀ l, IsOpenImmersion (g l).left]
    (hcov : ⨆ l, (g l).left.opensRange = ⊤) : ⨆ l, (A ◁ g l).left.opensRange = ⊤ := by
  refine eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ?_
  obtain ⟨l, hl⟩ : ∃ l, (snd A T).left z ∈ (g l).left.opensRange :=
    Opens.mem_iSup.1 (hcov ▸ trivial)
  exact ⟨l, by rw [opensRange_whiskerLeft_left]; exact hl⟩

variable [GrpObj A] {F : InvariantFrame A} {M : (A ⊗ B).left.Modules} {y : T ⟶ B}
  {κ : Type u} {V : κ → Over (Spec (CommRingCat.of k))} {y' : ∀ l, V l ⟶ B}

omit [GrpObj A] in
/-- The preimage of an open of `A × B` along a factorisation of points. -/
theorem preimage_whiskerLeft_eq {T' : Over (Spec (CommRingCat.of k))} {f : T' ⟶ T} {z : T' ⟶ B}
    (hf : f ≫ y = z) (U : (A ⊗ B).left.Opens) :
    (A ◁ z).left ⁻¹ᵁ U = (A ◁ f).left ⁻¹ᵁ ((A ◁ y).left ⁻¹ᵁ U) := by
  subst hf
  rw [whiskerLeft_comp]
  rfl

omit [GrpObj A] in
/-- Functions with the same product with a pulled back generator are equal. -/
theorem eq_of_smul_pulledSection_eq (hM : Scheme.Modules.IsInvertible M)
    {U : (A ⊗ B).left.Opens} {e : Γ(M, U)} (he : Scheme.Modules.IsGenerator M e)
    {c c' : Γ((A ⊗ T).left, (A ◁ y).left ⁻¹ᵁ U)}
    (h : c • (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl
        ((A ◁ y).left ⁻¹ᵁ U)) e) = c' • (Scheme.Modules.pullbackSectionHom (A ◁ y).left M
        (le_refl ((A ◁ y).left ⁻¹ᵁ U)) e)) : c = c' :=
  (isGenerator_pulledSection hM y he _ le_rfl).1 (by simpa only [Scheme.Modules.res_self] using h)

/-- Derivatives with the same pullbacks to an open cover are equal. -/
theorem FrameDerivative.eq_of_isPullbackDerivative_cover (hM : Scheme.Modules.IsInvertible M)
    (g : ∀ l, V l ⟶ T) (hg : ∀ l, g l ≫ y = y' l) [∀ l, IsOpenImmersion (g l).left]
    (hcov : ⨆ l, (g l).left.opensRange = ⊤) {a b : FrameDerivative F ((Scheme.Modules.pullback
        (A ◁ y).left).obj M)}
    {a' : ∀ l, FrameDerivative F ((Scheme.Modules.pullback (A ◁ (y' l)).left).obj M)}
    (ha : ∀ l, IsPullbackDerivative (g l) (hg l) a (a' l))
    (hb : ∀ l, IsPullbackDerivative (g l) (hg l) b (a' l)) : a = b := by
  refine FrameDerivative.eq_of_pulledSection hM fun i U e he => ?_
  obtain ⟨c, hc⟩ := exists_eq_smul_pulledSection hM a i he
  obtain ⟨c', hc'⟩ := exists_eq_smul_pulledSection hM b i he
  rw [hc, hc']
  congr 1
  refine Scheme.eq_of_app_eq_of_iSup_opensRange (fun l => (A ◁ g l).left)
    (iSup_opensRange_whiskerLeft g hcov) fun l => ?_
  have h := congrArg ((A ⊗ V l).left.presheaf.map
    (homOfLE (preimage_whiskerLeft_eq (hg l) U).ge).op)
    (eq_of_smul_pulledSection_eq hM he ((ha l i U e he c hc).symm.trans (hb l i U e he c' hc')))
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map] at h
  rw [Scheme.Hom.app_eq_appLE]
  exact h

set_option maxHeartbeats 1000000 in
-- the products are slow to unify
/-- Derivatives on an open cover, compatible on the overlaps, come from derivatives. -/
theorem FrameDerivative.exists_glue [IsCommMonObj A] (hM : Scheme.Modules.IsInvertible M)
    (g : ∀ l, V l ⟶ T) (hg : ∀ l, g l ≫ y = y' l) [∀ l, IsOpenImmersion (g l).left]
    (hcov : ⨆ l, (g l).left.opensRange = ⊤) (a : ∀ l, FrameDerivative F ((Scheme.Modules.pullback
        (A ◁ (y' l)).left).obj M))
    (hcomp : ∀ l m, ∃ (R : Over (Spec (CommRingCat.of k))) (z : R ⟶ B) (p : R ⟶ V l) (q : R ⟶ V m)
      (hp : p ≫ y' l = z) (hq : q ≫ y' m = z) (b : FrameDerivative F ((Scheme.Modules.pullback
          (A ◁ z).left).obj M)),
      IsOpenImmersion p.left ∧ p ≫ g l = q ≫ g m ∧
      Set.range (g l).left ∩ Set.range (g m).left ⊆ Set.range (p.left ≫ (g l).left) ∧
      IsPullbackDerivative p hp (a l) b ∧ IsPullbackDerivative q hq (a m) b) :
    ∃ a₀ : FrameDerivative F ((Scheme.Modules.pullback
        (A ◁ y).left).obj M), ∀ l, IsPullbackDerivative (g l) (hg l) a₀ (a l) := by
  let G := fun l => (A ◁ g l).left
  have hG : ⨆ l, (G l).opensRange = ⊤ := iSup_opensRange_whiskerLeft g hcov
  let D := fun (i : Fin F.rank) => globalDerivation (F.lift T i)
  let D' := fun l (i : Fin F.rank) => globalDerivation (F.lift (V l) i)
  have hD : ∀ i, Scheme.Modules.IsSheafDerivation (D i) := fun i =>
    isSheafDerivation_globalDerivation _
  have hDD : ∀ l i (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)),
      D' l i (G l ⁻¹ᵁ W) ((G l).app W r) = (G l).app W (D i W r) := fun l i =>
    (F.isLiftedField_lift T i).app_whiskerLeft (F.isLiftedField_lift (V l) i) (g l)
  -- all generators of `M`, and the values of the given derivatives on their pullbacks
  let P := Σ U : (A ⊗ B).left.Opens, {e : Γ(M, U) // Scheme.Modules.IsGenerator M e}
  choose c hc using fun l (i : Fin F.rank) (π : P) =>
    exists_eq_smul_pulledSection hM (a l) i π.2.2
  have hglue : ∀ i (π : P), ∃ c₀ : Γ((A ⊗ T).left, (A ◁ y).left ⁻¹ᵁ π.1), ∀ l,
      (G l).appLE _ _ (preimage_whiskerLeft_eq (hg l) π.1).le c₀ = c l i π := by
    intro i π
    refine Scheme.exists_appLE_eq_of_iSup_opensRange G hG
      (fun l => preimage_whiskerLeft_eq (hg l) π.1) (fun l => c l i π) fun l m => ?_
    obtain ⟨R, z, p, q, hp, hq, b, hpo, hpq, hrange, hb₁, hb₂⟩ := hcomp l m
    refine ⟨(A ⊗ R).left, (A ◁ p).left, (A ◁ q).left, inferInstance, ?_, ?_, fun hle => ?_⟩
    · simp only [G, ← Over.comp_left, ← whiskerLeft_comp, hpq]
    · intro x hx
      have : IsOpenImmersion (p ≫ g l).left := by rw [Over.comp_left]; infer_instance
      have hR := opensRange_whiskerLeft_left A (p ≫ g l)
      simp only [whiskerLeft_comp, Over.comp_left] at hR
      rw [hR]
      simp only [G, opensRange_whiskerLeft_left] at hx
      exact hrange hx
    · have h := congrArg ((A ⊗ R).left.presheaf.map
        (homOfLE (preimage_whiskerLeft_eq hp π.1).ge).op)
        (eq_of_smul_pulledSection_eq hM π.2.2
          ((hb₁ i π.1 π.2.1 π.2.2 _ (hc l i π)).symm.trans (hb₂ i π.1 π.2.1 π.2.2 _ (hc m i π))))
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
        Scheme.Hom.appLE_map] at h
      exact h
  choose c₀ hc₀ using hglue
  let φ := fun l => Scheme.Modules.transitionHom (whiskerLeft_comp_left (A := A) (hg l)) M
  let push := fun l => Scheme.Modules.pushApp (G l) (φ l)
  have : ∀ l, IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (G l)).homEquiv _ _).symm
      (φ l)) := fun l => Scheme.Modules.isIso_transitionHom _ M
  have hN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback
      (A ◁ y).left).obj M) := hM.pullback _
  -- restrictions of pulled back generators to the members of the cover
  have hpush : ∀ l (π : P) (W : (A ⊗ T).left.Opens) (h : W ≤ (A ◁ y).left ⁻¹ᵁ π.1),
      push l W (Scheme.Modules.res ((Scheme.Modules.pullback (A ◁ y).left).obj M) h
          (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl
          ((A ◁ y).left ⁻¹ᵁ π.1)) π.2.1)) =
        Scheme.Modules.res ((Scheme.Modules.pullback (A ◁ (y' l)).left).obj M)
          (((G l).preimage_mono h).trans (preimage_whiskerLeft_eq (hg l) π.1).ge)
          (Scheme.Modules.pullbackSectionHom (A ◁ (y' l)).left M (le_refl ((A ◁
              (y' l)).left ⁻¹ᵁ π.1)) π.2.1) := fun l π W h =>
    Scheme.Modules.pushApp_transitionHom_res (whiskerLeft_comp_left (A := A) (hg l)) M h
      (preimage_whiskerLeft_eq (hg l) π.1).le
      (((G l).preimage_mono h).trans (preimage_whiskerLeft_eq (hg l) π.1).ge) π.2.1
  have hcmap : ∀ l i (π : P) (W : (A ⊗ T).left.Opens) (h : W ≤ (A ◁ y).left ⁻¹ᵁ π.1),
      (G l).app W ((A ⊗ T).left.presheaf.map (homOfLE h).op (c₀ i π)) =
        (A ⊗ V l).left.presheaf.map
          (homOfLE (((G l).preimage_mono h).trans (preimage_whiskerLeft_eq (hg l) π.1).ge)).op
          (c l i π) := fun l i π W h => by
    rw [← hc₀ i π l, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  -- the glued values obey the rule for a change of generator
  have hrule : ∀ i (π ρ : P) (W : (A ⊗ T).left.Opens) (hπ : W ≤ (A ◁ y).left ⁻¹ᵁ π.1)
      (hρ : W ≤ (A ◁ y).left ⁻¹ᵁ ρ.1) (r : Γ((A ⊗ T).left, W)),
      Scheme.Modules.res ((Scheme.Modules.pullback (A ◁ y).left).obj M) hρ
          (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl
          ((A ◁ y).left ⁻¹ᵁ ρ.1)) ρ.2.1) =
        r • Scheme.Modules.res ((Scheme.Modules.pullback (A ◁ y).left).obj M) hπ
            (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl
            ((A ◁ y).left ⁻¹ᵁ π.1)) π.2.1) →
      (A ⊗ T).left.presheaf.map (homOfLE hρ).op (c₀ i ρ) * r =
        D i W r + r * (A ⊗ T).left.presheaf.map (homOfLE hπ).op (c₀ i π) := by
    intro i π ρ W hπ hρ r hr
    refine Scheme.eq_of_app_eq_of_iSup_opensRange G hG fun l => ?_
    simp only [map_add, map_mul, hcmap, ← hDD]
    have h := congrArg (push l W) hr
    simp only [push, Scheme.Modules.app_smul_pushforward] at h hpush
    rw [hpush, hpush] at h
    have hπ' := ((G l).preimage_mono hπ).trans (preimage_whiskerLeft_eq (hg l) π.1).ge
    refine ((isGenerator_pulledSection hM (y' l) π.2.2).res hπ' _ le_rfl).1 ?_
    simp only [Scheme.Modules.res_self]
    rw [mul_smul, ← h, ← Scheme.Modules.res_smul, ← hc l i ρ, ((a l).isDerivativeAlong i).res, h,
      ((a l).isDerivativeAlong i).smul, ← ((a l).isDerivativeAlong i).res, hc l i π,
      Scheme.Modules.res_smul, smul_smul, add_smul]
  choose op hop hval using fun i => Scheme.Modules.exists_isDerivativeAlong
    (M := ((Scheme.Modules.pullback (A ◁ y).left).obj M)) (hD i) (fun π : P => (A ◁ y).left ⁻¹ᵁ π.1)
    (fun x => by
      obtain ⟨U, hxU, e, he⟩ := hM.exists_isGenerator ((A ◁ y).left x)
      exact ⟨⟨U, e, he⟩, hxU⟩)
    (fun π : P => (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl
        ((A ◁ y).left ⁻¹ᵁ π.1)) π.2.1)) (fun π => isGenerator_pulledSection hM y π.2.2) (c₀ i)
    (hrule i)
  -- the given derivatives are the horizontal pullbacks, so the commutators vanish
  have hhor : ∀ l i (W : (A ⊗ T).left.Opens) (s : Γ(((Scheme.Modules.pullback
      (A ◁ y).left).obj M), W)),
      push l W (op i W s) = (a l).op i _ (push l W s) := by
    intro l i
    obtain ⟨b, ⟨hb, hbh⟩, -⟩ := Scheme.Modules.existsUnique_derivative_pullback
      (φ := φ l) hN (isSheafDerivation_globalDerivation (F.lift (V l) i)) (hDD l i) (hop i)
    have hba : b = (a l).op i := by
      refine hb.eq_of_generators ((a l).isDerivativeAlong i)
        (U := fun π : P => (A ◁ y' l).left ⁻¹ᵁ π.1)
        (fun x => ?_) (fun π : P => (Scheme.Modules.pullbackSectionHom (A ◁ (y' l)).left M
            (le_refl ((A ◁ (y' l)).left ⁻¹ᵁ π.1)) π.2.1))
        (fun π => isGenerator_pulledSection hM (y' l) π.2.2) fun π => ?_
      · obtain ⟨U, hxU, e, he⟩ := hM.exists_isGenerator ((A ◁ y' l).left x)
        exact ⟨⟨U, e, he⟩, hxU⟩
      · rw [Scheme.Modules.value_pullbackSection_of_horizontal (whiskerLeft_comp_left (hg l)) M hb
          hbh π.2.1 (c₀ i π) (hval i π) (preimage_whiskerLeft_eq (hg l) π.1).le, hc₀ i π l, hc]
    exact hba ▸ hbh
  have hcommute : ∀ i j (W : (A ⊗ T).left.Opens) (s : Γ(((Scheme.Modules.pullback
      (A ◁ y).left).obj M), W)),
      op i W (op j W s) = op j W (op i W s) := fun i j =>
    Scheme.Modules.derivative_comm_of_cover hN G hG φ
      (fun W r =>
        (F.isLiftedField_lift T i).comm (F.isLiftedField_lift T j) (F.bracket_eq_zero i j) W r)
      (hop i) (hop j) (fun l => hhor l i) (fun l => hhor l j) fun l => (a l).comm i j
  refine ⟨⟨op, hop, hcommute⟩, fun l i U e he c' hc' => ?_⟩
  have hc'' : c' = c₀ i ⟨U, e, he⟩ :=
    eq_of_smul_pulledSection_eq hM he (hc'.symm.trans (hval i ⟨U, e, he⟩))
  rw [hc'', hc₀ i ⟨U, e, he⟩ l]
  exact hc l i ⟨U, e, he⟩

variable [IsCommMonObj A] (F) (hM : Scheme.Modules.IsInvertible M)

/-- The presheaf of connections satisfies the sheaf condition for open covers. -/
theorem isSheafFor_connectionFunctor {S : Over B.left} {U : κ → Over B.left} (j : ∀ l, U l ⟶ S)
    [∀ l, IsOpenImmersion (j l).left] (hcov : ⨆ l, (j l).left.opensRange = ⊤) :
    Presieve.IsSheafFor (connectionFunctor F hM) (Presieve.ofArrows U j) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  let g := fun l => (Over.map B.hom).map (j l)
  have : ∀ l, IsOpenImmersion (g l).left := fun l => inferInstanceAs (IsOpenImmersion (j l).left)
  have hcomp : ∀ l m, ∃ (R : Over (Spec (CommRingCat.of k))) (z : R ⟶ B)
      (p : R ⟶ (Over.map B.hom).obj (U l)) (q : R ⟶ (Over.map B.hom).obj (U m))
      (hp : p ≫ point (U l) = z) (hq : q ≫ point (U m) = z) (b : FrameDerivative F
          ((Scheme.Modules.pullback (A ◁ z).left).obj M)),
      IsOpenImmersion p.left ∧ p ≫ g l = q ≫ g m ∧
      Set.range (g l).left ∩ Set.range (g m).left ⊆ Set.range (p.left ≫ (g l).left) ∧
      IsPullbackDerivative p hp (x l) b ∧ IsPullbackDerivative q hq (x m) b := by
    intro l m
    let R : Over B.left := Over.mk (pullback.fst (j l).left (j m).left ≫ (U l).hom)
    let p : R ⟶ U l := Over.homMk (pullback.fst (j l).left (j m).left)
    let q : R ⟶ U m := Over.homMk (pullback.snd (j l).left (j m).left) (by
      change pullback.snd _ _ ≫ (U m).hom = pullback.fst _ _ ≫ (U l).hom
      rw [← Over.w (j m), ← Over.w (j l), pullback.condition_assoc])
    have hpq : p ≫ j l = q ≫ j m := Over.OverMorphism.ext pullback.condition
    refine ⟨(Over.map B.hom).obj R, point R, (Over.map B.hom).map p, (Over.map B.hom).map q,
      map_comp_point p, map_comp_point q, restrictDerivatives F hM p (x l),
      inferInstanceAs (IsOpenImmersion (pullback.fst (j l).left (j m).left)), ?_, ?_,
      isPullbackDerivative_restrictDerivatives F hM p (x l), ?_⟩
    · simp only [g, ← Functor.map_comp, hpq]
    · exact (IsOpenImmersion.range_pullback_to_base_of_left (j l).left (j m).left).ge
    · have h : restrictDerivatives F hM p (x l) = restrictDerivatives F hM q (x m) :=
        hx l m R p q hpq
      rw [h]
      exact isPullbackDerivative_restrictDerivatives F hM q (x m)
  obtain ⟨a₀, ha₀⟩ := FrameDerivative.exists_glue hM g (fun l => map_comp_point (j l)) hcov x hcomp
  refine ⟨a₀, fun l => restrictDerivatives_eq F hM (j l) (ha₀ l), fun b hb => ?_⟩
  refine FrameDerivative.eq_of_isPullbackDerivative_cover hM g (fun l => map_comp_point (j l))
    hcov (fun l => ?_) ha₀
  have h : restrictDerivatives F hM (j l) b = x l := hb l
  exact h ▸ isPullbackDerivative_restrictDerivatives F hM (j l) b

/-- The presheaf of connections is a sheaf on the big Zariski site of `B`. -/
theorem isSheaf_connectionFunctor :
    Presieve.IsSheaf (Scheme.zariskiTopology.over B.left) (connectionFunctor F hM) :=
  isSheaf_over_of_forall_openCover fun j _ hcov => isSheafFor_connectionFunctor F hM j hcov

end ClassicalLanglands

end
