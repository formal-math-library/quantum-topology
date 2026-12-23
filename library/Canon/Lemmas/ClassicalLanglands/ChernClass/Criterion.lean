/-
A necessary condition for the vanishing of the first Chern class of a line bundle.
-/
import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# When the first Chern class vanishes

If the class of a line bundle is zero, then on the overlap of two frames, each on an open that is
the smallest neighbourhood of some point, the logarithmic derivative of the change of frame is,
on an operator that kills `1`, a difference of regular functions plus the operator applied to a
function on the overlap.

## Main results

* `ClassicalLanglands.exists_of_chernClass_eq_zero`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry

namespace SheafOfModules

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- An epimorphism of sheaves of modules is surjective on the sections over an open that is the
smallest neighbourhood of a point. -/
theorem exists_preimage_of_minimal {M N : SheafOfModules.{u} R} (p : M ⟶ N) [Epi p]
    {U : Opens T} {x : T} (hx : x ∈ U) (hmin : ∀ V : Opens T, x ∈ V → U ≤ V)
    (s : N.val.obj (op U)) : ∃ r : M.val.obj (op U), p.val.app (op U) r = s := by
  have := AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map R p
  have hs : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map p) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  obtain ⟨V, ι, hV, hxV⟩ := Presheaf.imageSieve_mem (J := Opens.grothendieckTopology T)
    ((SheafOfModules.toSheaf R).map p).hom (U := op U) s x hx
  obtain rfl : V = U := le_antisymm ι.le (hmin V hxV)
  obtain ⟨r, hr⟩ := hV
  refine ⟨r, hr.trans ?_⟩
  rw [show ι.op = 𝟙 (op V) from rfl]
  exact ConcreteCategory.congr_hom (((SheafOfModules.toSheaf R).obj N).obj.map_id (op V)) s

end SheafOfModules

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra sectionOperatorsRing

/-- The generator of `D_X` on an open. -/
def operatorsOne (U : X.left.Opens) :
    (SheafOfModules.unit (differentialOperatorSheaf X)).val.obj (op U) :=
  (1 : differentialOperatorsOn X U)

/-- A morphism from the logarithmic extension into an injective module that extends the inclusion
of `O_X` and, modulo `O_X`, comes from a global section of the quotient. -/
theorem exists_injective_data (L : X.left.Modules) (hL : HasFrames L)
    (h0 : chernClass X L hL = 0) :
    ∃ (I Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (ι : structureModule X ⟶ I)
      (p : I ⟶ Q) (w : ι ≫ p = 0) (_ : (ShortComplex.mk ι p w).ShortExact)
      (φ : logExtension X L ⟶ I)
      (q : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ Q),
      functionsToLogExtension X L ≫ φ = ι ∧
        φ ≫ p = logExtensionToAugmentation X L ≫ augmentationInclusion X ≫ q := by
  let := SheafOfModules.hasExt (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have hlog := logSequence_shortExact X L hL
  obtain ⟨y0, hy0⟩ := Abelian.Ext.contravariant_sequence_exact₁
    (augmentationSequence_shortExact X) (structureModule X) hlog.extClass rfl h0
  let ι := Injective.ι (structureModule X)
  let SI : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hSI : SI.ShortExact :=
    { exact := SI.exact_of_g_is_cokernel (cokernelIsCokernel ι) }
  have : Injective SI.X₂ := inferInstanceAs (Injective (Injective.under (structureModule X)))
  obtain ⟨q0, hq0⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hSI y0
    (Abelian.Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨q, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 q0
  have hmono : Mono (functionsToLogExtension X L) := hlog.mono_f
  let φ0 : (logSequence X L).X₂ ⟶ SI.X₂ :=
    @Injective.factorThru _ _ (Injective.under (structureModule X)) (structureModule X)
      (logExtension X L) _ ι (functionsToLogExtension X L) hmono
  have hφ0 : (logSequence X L).f ≫ φ0 = ι :=
    @Injective.comp_factorThru _ _ (Injective.under (structureModule X)) (structureModule X)
      (logExtension X L) _ ι (functionsToLogExtension X L) hmono
  have := hlog.epi_g
  obtain ⟨ψ, hψ⟩ : ∃ ψ, (logSequence X L).g ≫ ψ = φ0 ≫ SI.g :=
    ⟨_, hlog.exact.g_desc (φ0 ≫ SI.g)
      (by rw [← Category.assoc, hφ0]; exact cokernel.condition ι)⟩
  let F : logSequence X L ⟶ SI :=
    { τ₁ := 𝟙 _, τ₂ := φ0, τ₃ := ψ
      comm₁₂ := (Category.id_comp _).trans hφ0.symm
      comm₂₃ := hψ.symm }
  have hnat : hlog.extClass = (Abelian.Ext.mk₀ ψ).comp hSI.extClass (zero_add 1) :=
    (Abelian.Ext.comp_mk₀_id _).symm.trans (ShortComplex.ShortExact.extClass_naturality hlog hSI F)
  let q' : (logSequence X L).X₃ ⟶ SI.X₃ := (augmentationSequence X).f ≫ q
  have hzero : (Abelian.Ext.mk₀ (ψ - q')).comp hSI.extClass
      (zero_add 1) = 0 := by
    rw [sub_eq_add_neg, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp, Abelian.Ext.mk₀_neg,
      Abelian.Ext.neg_comp]
    refine add_neg_eq_zero.2 (hnat.symm.trans (hy0.symm.trans ?_))
    rw [← hq0, ← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
    rfl
  obtain ⟨η0, hη0⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSI _ (zero_add 1) hzero
  obtain ⟨η, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 η0
  rw [Abelian.Ext.mk₀_comp_mk₀] at hη0
  have hη : η ≫ SI.g = ψ - q' := (Abelian.Ext.mk₀_bijective _ _).1 hη0
  let φ : (logSequence X L).X₂ ⟶ SI.X₂ := φ0 - (logSequence X L).g ≫ η
  have hf : (logSequence X L).f ≫ φ = ι := by
    simp only [φ, Preadditive.comp_sub, hφ0]
    rw [← Category.assoc, (logSequence X L).zero, zero_comp]
    exact sub_zero _
  have hg' : φ ≫ SI.g = (logSequence X L).g ≫ q' := by
    simp only [φ, Preadditive.sub_comp, Category.assoc, hη, Preadditive.comp_sub, hψ,
      sub_sub_cancel]
  exact ⟨_, _, ι, cokernel.π ι, cokernel.condition ι, hSI, φ, q, hf, hg'⟩

omit [CharZero k] in
/-- The sections over an open of a short exact sequence are left exact. -/
theorem exists_of_app_eq_zero {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hS : S.ShortExact) (U : X.left.Opens) (s : S.X₂.val.obj (op U))
    (h : S.g.val.app (op U) s = 0) : ∃ r, S.f.val.app (op U) r = s := by
  have hl := hS.exact.map_of_mono_of_preservesKernel
    (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op U)) hS.mono_f inferInstance
  rw [ShortComplex.moduleCat_exact_iff] at hl
  exact hl s h

omit [CharZero k] in
/-- The sections over an open of a monomorphism are injective. -/
theorem app_injective {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    [Mono f] (U : X.left.Opens) : Function.Injective (f.val.app (op U)) :=
  (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op U)).map f)))

variable {X}

section Data

variable {L : X.left.Modules} {I Q : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {ι : structureModule X ⟶ I} {p : I ⟶ Q} {w : ι ≫ p = 0} {φ : logExtension X L ⟶ I}
  {q : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ Q}

/-- The action of an operator on a section of a module. -/
abbrev act {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}
    (R : differentialOperatorsOn X U) (m : M.val.obj (op U)) : M.val.obj (op U) :=
  HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op U)) R m

/-- Near a point with a smallest neighbourhood the map differs from a function by the action. -/
theorem exists_side (hS : (ShortComplex.mk ι p w).ShortExact)
    (hg : φ ≫ p = logExtensionToAugmentation X L ≫ augmentationInclusion X ≫ q)
    {U : X.left.Opens} {x : X.left} (hx : x ∈ U) (hmin : ∀ V : X.left.Opens, x ∈ V → U ≤ V)
    (z : logExtensionSections X L U) :
    ∃ (a : Γ(X.left, U)) (i : I.val.obj (op U)),
      φ.val.app (op U) z = ι.val.app (op U) a + act z.1.2 i ∧
        p.val.app (op U) i = q.val.app (op U) (operatorsOne X U) := by
  have : Epi p := hS.epi_g
  obtain ⟨i, hi⟩ := SheafOfModules.exists_preimage_of_minimal p hx hmin
    (q.val.app (op U) (operatorsOne X U))
  obtain ⟨a, ha⟩ := exists_of_app_eq_zero X hS U (φ.val.app (op U) z - act z.1.2 i) (by
    show p.val.app (op U) (φ.val.app (op U) z - act z.1.2 i) = 0
    rw [map_sub, sub_eq_zero]
    refine (congrArg (fun m => m.val.app (op U) z) hg).trans ?_
    refine Eq.trans ?_ ((map_smul (p.val.app (op U)).hom _ i).symm)
    refine Eq.trans ?_ (congrArg (act z.1.2) hi.symm)
    refine Eq.trans ?_ (map_smul (q.val.app (op U)).hom _ (operatorsOne X U))
    exact congrArg (q.val.app (op U)) (mul_one z.1.2).symm)
  exact ⟨a, i, eq_add_of_sub_eq ha.symm, hi⟩

/-- The formula restricted to a smaller open. -/
theorem map_side {U W : X.left.Opens} (h : W ≤ U) (z : logExtensionSections X L U)
    (a : Γ(X.left, U)) (i : I.val.obj (op U))
    (e : φ.val.app (op U) z = ι.val.app (op U) a + act z.1.2 i) :
    φ.val.app (op W) (restrictLogExtension X L h z) =
      ι.val.app (op W) (restrictSections X h a) +
        act (restrictOperators X h z.1.2) (I.val.map (homOfLE h).op i) := by
  refine (PresheafOfModules.naturality_apply φ.val (homOfLE h).op z).trans ?_
  refine (congrArg (I.val.map (homOfLE h).op) e).trans ?_
  refine (map_add _ _ _).trans (congrArg₂ (· + ·)
    (PresheafOfModules.naturality_apply ι.val (homOfLE h).op a).symm ?_)
  exact map_smul (I.val.map (homOfLE h).op).hom _ i

set_option maxHeartbeats 2000000 in
/-- Two sections with the same operator differ, on a common smaller open, by a function that is a
difference of regular ones plus the operator applied to a function. -/
theorem exists_overlap (hL : HasFrames L) (hS : (ShortComplex.mk ι p w).ShortExact)
    (hf : functionsToLogExtension X L ≫ φ = ι) {U V W : X.left.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (z : logExtensionSections X L U) (z' : logExtensionSections X L V)
    (hz : restrictOperators X hU z.1.2 = restrictOperators X hV z'.1.2)
    (a : Γ(X.left, U)) (i : I.val.obj (op U))
    (e : φ.val.app (op U) z = ι.val.app (op U) a + act z.1.2 i)
    (hi : p.val.app (op U) i = q.val.app (op U) (operatorsOne X U))
    (b : Γ(X.left, V)) (j : I.val.obj (op V))
    (e' : φ.val.app (op V) z' = ι.val.app (op V) b + act z'.1.2 j)
    (hj : p.val.app (op V) j = q.val.app (op V) (operatorsOne X V)) :
    ∃ h : Γ(X.left, W), restrictLogExtension X L hU z - restrictLogExtension X L hV z' =
      functionSection X L W (restrictSections X hU a - restrictSections X hV b +
        (restrictOperators X hU z.1.2).1 ⟨W, le_rfl⟩ h) := by
  let iW : I.val.obj (op W) := I.val.map (homOfLE hU).op i
  let jW : I.val.obj (op W) := I.val.map (homOfLE hV).op j
  obtain ⟨h, hh⟩ := exists_of_app_eq_zero X hS W (iW - jW) (by
    show p.val.app (op W) (iW - jW) = 0
    rw [map_sub, sub_eq_zero]
    refine (PresheafOfModules.naturality_apply p.val (homOfLE hU).op i).trans ?_
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply p.val (homOfLE hV).op j).symm
    refine (congrArg (Q.val.map (homOfLE hU).op) hi).trans
      (Eq.trans ?_ (congrArg (Q.val.map (homOfLE hV).op) hj).symm)
    exact (PresheafOfModules.naturality_apply q.val (homOfLE hU).op _).symm.trans
      (PresheafOfModules.naturality_apply q.val (homOfLE hV).op (operatorsOne X V)))
  obtain ⟨δ, hδ⟩ := exists_functionSection_eq hL
    (restrictLogExtension X L hU z - restrictLogExtension X L hV z') (sub_eq_zero.2 hz)
  refine ⟨h, hδ.symm.trans (congrArg (functionSection X L W) ?_)⟩
  have : Mono ι := hS.mono_f
  refine app_injective X ι W ?_
  refine (congrArg (fun m => m.val.app (op W) δ) hf).symm.trans ?_
  refine (congrArg (φ.val.app (op W)) hδ).trans ?_
  refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) (map_side hU z a i e)
    (map_side hV z' b j e')).trans ?_)
  have e3 : act (restrictOperators X hU z.1.2) iW - act (restrictOperators X hU z.1.2) jW =
      ι.val.app (op W) ((restrictOperators X hU z.1.2).1 ⟨W, le_rfl⟩ h) := by
    refine ((smul_sub _ _ _).symm.trans (congrArg (act (restrictOperators X hU z.1.2)) hh.symm)).trans ?_
    exact (map_smul (ι.val.app (op W)).hom _ h).symm
  refine Eq.trans ?_ ((map_add (ι.val.app (op W)).hom _ _).trans
    (congrArg₂ (· + ·) (map_sub (ι.val.app (op W)).hom (restrictSections X hU a)
      (restrictSections X hV b)) e3.symm)).symm
  rw [← hz]
  exact add_sub_add_comm _ _ _ _

end Data

variable (X)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- If the class of a line bundle vanishes, `P (log g)` is regular on either side up to the value
of `P` at a function on the overlap. -/
theorem exists_of_chernClass_eq_zero (L : X.left.Modules) (hL : HasFrames L)
    (h0 : chernClass X L hL = 0) (c d : Frame L ⊤) (x y : X.left) (hx : x ∈ c.support.1)
    (hy : y ∈ d.support.1) (hcmin : ∀ V : X.left.Opens, x ∈ V → c.support.1 ≤ V)
    (hdmin : ∀ V : X.left.Opens, y ∈ V → d.support.1 ≤ V) (W : X.left.affineOpens)
    (hWc : W.1 ≤ c.support.1) (hWd : W.1 ≤ d.support.1) (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE hWd).op d.vec =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE hWc).op c.vec)
    (P : differentialOperatorsOn X ⊤) (hP : P ∈ augmentationSections X ⊤) :
    ∃ (a : Γ(X.left, c.support.1)) (b : Γ(X.left, d.support.1)) (h : Γ(X.left, W.1)),
      logDerivative g (operatorAt P W le_top) =
        restrictSections X hWc a - restrictSections X hWd b + P.1 ⟨W.1, le_top⟩ h := by
  obtain ⟨I, Q, ι, p, w, hS, φ, q, hf, hgφ⟩ := exists_injective_data X L hL h0
  obtain ⟨z, hz⟩ := exists_logExtension_lift c P hP
  obtain ⟨z', hz'⟩ := exists_logExtension_lift d P hP
  obtain ⟨a, i, e, hi⟩ := exists_side hS hgφ hx hcmin z
  obtain ⟨b, j, e', hj⟩ := exists_side hS hgφ hy hdmin z'
  obtain ⟨h, hδ⟩ := exists_overlap hL hS hf hWc hWd z z' (by rw [hz, hz']; rfl) a i e hi b j e' hj
  let cW : Frame L W.1 := c.restrict W hWc le_rfl
  let dW : Frame L W.1 := d.restrict W hWd le_rfl
  have htr := logExtensionSections_transition (restrictLogExtension X L hWd z').2 cW dW le_rfl g
    (hg.trans (congrArg _ (map_map_sections hWc le_rfl c.vec).symm))
  have hc := logExtensionSections_restrict z.2 (Frame.mk c.support le_rfl c.vec c.isFrame)
    (c.restrict W hWc hWc) hWc rfl
  have hd := logExtensionSections_restrict z'.2 (Frame.mk d.support le_rfl d.vec d.isFrame)
    (d.restrict W hWd hWd) hWd rfl
  have hop : operatorAt (restrictLogExtension X L hWd z').1.2 W le_rfl = operatorAt P W le_top :=
    Subtype.ext (congrArg
      (fun R : differentialOperatorsOn X d.support.1 => R.1 ⟨W.1, hWd⟩) hz')
  have hPh : (restrictOperators X hWc z.1.2).1 ⟨W.1, le_rfl⟩ h = P.1 ⟨W.1, le_top⟩ h := by
    rw [hz]; rfl
  have hval := congrArg (fun u : logExtensionSections X L W.1 => (u.1.1 cW).fn) hδ
  let fc : Γ(X.left, c.support.1) := (z.1.1 (Frame.mk c.support le_rfl c.vec c.isFrame)).fn
  let fd : Γ(X.left, d.support.1) := (z'.1.1 (Frame.mk d.support le_rfl d.vec d.isFrame)).fn
  let u : Γ(X.left, W.1) := ((restrictLogExtension X L hWc z).1.1 cW).fn
  let v : Γ(X.left, W.1) := ((restrictLogExtension X L hWd z').1.1 cW).fn
  let v' : Γ(X.left, W.1) := ((restrictLogExtension X L hWd z').1.1 dW).fn
  have ec : restrictSections X hWc fc = u := hc.symm
  have ed : restrictSections X hWd fd = v' := hd.symm
  refine ⟨a - fc, b - fd, h, ?_⟩
  rw [map_sub, map_sub, ec, ed, ← hPh]
  have htr' : v' = v + logDerivative g (operatorAt P W le_top) :=
    htr.trans (congrArg₂ (· + ·) (restrictSections_self X W.1 _) (congrArg (logDerivative g) hop))
  have hval' : u - v = restrictSections X hWc a - restrictSections X hWd b +
      (restrictOperators X hWc z.1.2).1 ⟨W.1, le_rfl⟩ h :=
    hval.trans (restrictSections_self X _ _)
  rw [htr']
  linear_combination (norm := abel) hval'

end ClassicalLanglands
