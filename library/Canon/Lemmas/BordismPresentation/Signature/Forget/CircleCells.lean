/-
The cells of the circle in a bicategory of bordisms, read in the bordism bicategory.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Forget.CircleTransfer
import Canon.Lemmas.BordismPresentation.Signature.Forget.PieceComparisons
import Canon.Lemmas.BordismPresentation.Signature.Forget.StructureComparisons

/-!
# Cells of the circle in the bordism bicategory

The classes of cells of the circle of a bicategory of bordisms, carried along the comparisons of
composites, tensor products and identities and along the comparisons of the structure 1-cells,
are cells of the circle of `BordismB.BordismBicat 1`.

## Main results

* `BordismB.MonoidalCells.IsCircleCells.forget`: the forwarded cells are cells of the circle.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Function

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells 1 M obj hom hom₂) {a b t₁ t₂ t₀ k k' kk e₀ : M.carrier}
  {X Y T₁ T₂ T₀ L L' L'' E : (BordismBicat 1).carrier}

/-- The bijection of an isomorphism of bordisms. -/
private def pointsEquiv {U V : ClosedOrientedManifold 1} {f g : BordismB U V}
    (φ : CollarDiffeo f g) : f.carrier ≃ g.carrier :=
  φ.toDiffeomorph.toEquiv

/-- The inverse of the 2-cell of an isomorphism of bordisms. -/
private theorem inv_eq_ofDiffeo {U V : CobBicat 1} {f g : U ⟶ V} {i : f ≅ g}
    {φ : CollarDiffeo f g} (h : i.hom = Class.ofDiffeo φ) : i.inv = Class.ofDiffeo φ.symm := by
  obtain rfl : i = mapCyl φ := Iso.ext h
  rfl

include K

/-- A fibrewise map read through an isomorphism exact on the collars is fibrewise. -/
theorem isFibrewise_read {hx : obj a = X} {hy : obj b = Y} {f : a ⟶ b} {f' : X ⟶ Y}
    (φ : CollarDiffeo (K.bord hx hy f) f')
    (hi : ∀ q, φ.toDiffeomorph (BordismB.inCollar (K.bord hx hy f) q) = BordismB.inCollar f' q)
    (ho : ∀ q, φ.toDiffeomorph (BordismB.outCollar (K.bord hx hy f) q) = BordismB.outCollar f' q)
    {τ : (hom f).carrier → (hom f).carrier} (h : IsFibrewise τ) :
    IsFibrewise (((K.bordEquiv hx hy f).trans (pointsEquiv φ)) ∘ τ ∘
      ((K.bordEquiv hx hy f).trans (pointsEquiv φ)).symm) := by
  subst hx hy
  refine cast (congrArg IsFibrewise (funext fun p => ?_)) (h.transfer φ hi ho)
  refine congrArg (fun z => φ.toDiffeomorph (τ z)) ?_
  exact ((pointsEquiv φ).eq_symm_apply).2 (φ.apply_symm_apply p)

/-- The model of a pair of pants, read in the bordism bicategory. -/
theorem isPantsModel_bord (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    {ι : (hom f).carrier → ℂ} (h : IsPantsModel (hom f) ι) :
    IsPantsModel (K.bord hx hy f) (ι ∘ (K.bordEquiv hx hy f).symm) := by
  subst hx hy
  exact h

/-- The model of a disc, read in the bordism bicategory. -/
theorem isDiscModel_bord (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    {κ : (hom f).carrier → ℂ} (h : IsDiscModel (hom f) κ) :
    IsDiscModel (K.bord hx hy f) (κ ∘ (K.bordEquiv hx hy f).symm) := by
  subst hx hy
  exact h

/-- An associator class, forwarded along comparisons which respect the pieces. -/
theorem forget_isAssociatorClass (h₁ : obj t₁ = T₁) (h₂ : obj t₂ = T₂) (hb : obj b = Y)
    {w : t₀ ⟶ b} {c : k ⟶ k'} {p : t₁ ⟶ kk} {q : t₂ ⟶ kk} {r : t₁ ⟶ t₂} {y : t₂ ⟶ b}
    {x z : t₁ ⟶ b} {α : x ⟶ z} {W' : T₀ ⟶ Y} {C' : L ⟶ L'} {P' : T₁ ⟶ L''} {Q' : T₂ ⟶ L''}
    {R' : T₁ ⟶ T₂} {Y' : T₂ ⟶ Y} {X' Z' : T₁ ⟶ Y}
    {σ : (hom w).carrier → (hom w).carrier}
    {i₁ : (hom p).carrier → (hom x).carrier} {i₂ : (hom w).carrier → (hom x).carrier}
    {il : (hom w).carrier → (hom p).carrier} {ir : (hom c).carrier → (hom p).carrier}
    {l₁ : (hom r).carrier → (hom z).carrier} {l₂ : (hom y).carrier → (hom z).carrier}
    {k₁ : (hom q).carrier → (hom y).carrier} {k₂ : (hom w).carrier → (hom y).carrier}
    {kl : (hom c).carrier → (hom q).carrier} {kr : (hom w).carrier → (hom q).carrier}
    {σ' : BordismB.carrier W' → BordismB.carrier W'}
    {i₁' : BordismB.carrier P' → BordismB.carrier X'}
    {i₂' : BordismB.carrier W' → BordismB.carrier X'}
    {il' : BordismB.carrier W' → BordismB.carrier P'}
    {ir' : BordismB.carrier C' → BordismB.carrier P'}
    {l₁' : BordismB.carrier R' → BordismB.carrier Z'}
    {l₂' : BordismB.carrier Y' → BordismB.carrier Z'}
    {k₁' : BordismB.carrier Q' → BordismB.carrier Y'}
    {k₂' : BordismB.carrier W' → BordismB.carrier Y'}
    {kl' : BordismB.carrier C' → BordismB.carrier Q'}
    {kr' : BordismB.carrier W' → BordismB.carrier Q'}
    (h : (hom₂ α).IsAssociatorClass σ i₁ i₂ il ir l₁ l₂ k₁ k₂ kl kr)
    {i : K.bord h₁ hb x ≅ X'} {j : K.bord h₁ hb z ≅ Z'} {Φ : CollarDiffeo (K.bord h₁ hb x) X'}
    {Ψ : CollarDiffeo (K.bord h₁ hb z) Z'} (hi : i.hom = Class.ofDiffeo Φ)
    (hj : j.hom = Class.ofDiffeo Ψ) (eW : (hom w).carrier ≃ BordismB.carrier W')
    (eC : (hom c).carrier ≃ BordismB.carrier C') (eP : (hom p).carrier ≃ BordismB.carrier P')
    (eQ : (hom q).carrier ≃ BordismB.carrier Q') (eR : (hom r).carrier ≃ BordismB.carrier R')
    (eY : (hom y).carrier ≃ BordismB.carrier Y')
    (hσ : ∀ v, eW (σ v) = σ' (eW v))
    (hC : ∀ t, IsFibrewise t → IsFibrewise (eC ∘ t ∘ eC.symm))
    (hR : ∀ t, IsFibrewise t → IsFibrewise (eR ∘ t ∘ eR.symm))
    (a₁ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (i₁ v)) = i₁' (eP v))
    (a₂ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (i₂ v)) = i₂' (eW v))
    (al : ∀ v, eP (il v) = il' (eW v)) (ar : ∀ v, eP (ir v) = ir' (eC v))
    (g₁ : ∀ v, Ψ.toDiffeomorph (K.bordEquiv h₁ hb z (l₁ v)) = l₁' (eR v))
    (g₂ : ∀ v, Ψ.toDiffeomorph (K.bordEquiv h₁ hb z (l₂ v)) = l₂' (eY v))
    (f₁ : ∀ v, eY (k₁ v) = k₁' (eQ v)) (f₂ : ∀ v, eY (k₂ v) = k₂' (eW v))
    (fl : ∀ v, eQ (kl v) = kl' (eC v)) (fr : ∀ v, eQ (kr v) = kr' (eW v)) :
    Class.IsAssociatorClass (i.inv ≫ K.forget h₁ hb α ≫ j.hom) σ' i₁' i₂' il' ir' l₁' l₂' k₁'
      k₂' kl' kr' := by
  rw [inv_eq_ofDiffeo hi, hj]
  subst h₁ h₂ hb
  exact h.transfer Φ Ψ eW eC eP eQ eR eY hσ hC hR a₁ a₂ al ar g₁ g₂ f₁ f₂ fl fr

/-- A unitor class, forwarded along comparisons which respect the pieces. -/
theorem forget_isUnitorClass (h₁ : obj t₁ = T₁) (hb : obj b = Y)
    {w : t₀ ⟶ b} {c : k ⟶ k'} {d : e₀ ⟶ k'} {p : t₁ ⟶ kk} {x r : t₁ ⟶ b} {α : x ⟶ r}
    {W' : T₀ ⟶ Y} {C' : L ⟶ L'} {D' : E ⟶ L'} {P' : T₁ ⟶ L''} {X' R' : T₁ ⟶ Y}
    {σ : (hom w).carrier → (hom w).carrier} {δ : (hom d).carrier → (hom d).carrier}
    {i₁ : (hom p).carrier → (hom x).carrier} {i₂ : (hom w).carrier → (hom x).carrier}
    {pd : (hom d).carrier → (hom p).carrier} {pc : (hom c).carrier → (hom p).carrier}
    {σ' : BordismB.carrier W' → BordismB.carrier W'}
    {δ' : BordismB.carrier D' → BordismB.carrier D'}
    {i₁' : BordismB.carrier P' → BordismB.carrier X'}
    {i₂' : BordismB.carrier W' → BordismB.carrier X'}
    {pd' : BordismB.carrier D' → BordismB.carrier P'}
    {pc' : BordismB.carrier C' → BordismB.carrier P'}
    (h : (hom₂ α).IsUnitorClass σ δ i₁ i₂ pd pc)
    {i : K.bord h₁ hb x ≅ X'} {j : K.bord h₁ hb r ≅ R'} {Φ : CollarDiffeo (K.bord h₁ hb x) X'}
    (hi : i.hom = Class.ofDiffeo Φ) (hj : IsStrict j) (eW : (hom w).carrier ≃ BordismB.carrier W')
    (eD : (hom d).carrier ≃ BordismB.carrier D') (eC : (hom c).carrier ≃ BordismB.carrier C')
    (eP : (hom p).carrier ≃ BordismB.carrier P')
    (hσ : ∀ v, eW (σ v) = σ' (eW v)) (hδ : ∀ v, eD (δ v) = δ' (eD v))
    (hC : ∀ t, IsFibrewise t → IsFibrewise (eC ∘ t ∘ eC.symm))
    (a₁ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (i₁ v)) = i₁' (eP v))
    (a₂ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (i₂ v)) = i₂' (eW v))
    (ad : ∀ v, eP (pd v) = pd' (eD v)) (ac : ∀ v, eP (pc v) = pc' (eC v)) :
    Class.IsUnitorClass (i.inv ≫ K.forget h₁ hb α ≫ j.hom) σ' δ' i₁' i₂' pd' pc' := by
  obtain ⟨Ψ, hj, hin, hout⟩ := hj
  rw [inv_eq_ofDiffeo hi, hj]
  subst h₁ hb
  exact h.transfer Φ Ψ eW eD eC eP hσ hδ hC (fun t ht => ht.transfer Ψ hin hout) a₁ a₂ ad ac

/-- A Dehn twist, forwarded along a comparison exact on the collars. -/
theorem forget_isDehnTwist (hx : obj a = X) {f : a ⟶ a} {f' : X ⟶ X} {θ : f ⟶ f}
    (h : (hom₂ θ).IsDehnTwist) {i : K.bord hx hx f ≅ f'} (hi : IsStrict i) :
    Class.IsDehnTwist (i.inv ≫ K.forget hx hx θ ≫ i.hom) := by
  obtain ⟨Φ, hi, hin, hout⟩ := hi
  rw [inv_eq_ofDiffeo hi, hi]
  subst hx
  exact h.transfer Φ hin hout

/-- The clockwise exchange of the legs, forwarded along comparisons which respect the pieces. -/
theorem forget_isLegExchange (h₁ : obj t₁ = T₁) (hb : obj b = Y) {w x : t₁ ⟶ b} {s : t₁ ⟶ t₁}
    {X' : T₁ ⟶ Y} {S' : BordismB T₁.as T₁.as} {β : w ⟶ x} {ι : (hom w).carrier → ℂ}
    {g : (obj t₁).carrier → (obj t₁).carrier}
    {c : (Set.Icc (0 : ℝ) 1 × (obj t₁).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
      (hom s).carrier} (hc : IsProduct (hom s) g c)
    {ψ : (hom w).carrier → (hom x).carrier} (hβ : (hom₂ β).IsMappingCylinder ψ)
    {il : (hom s).carrier → (hom x).carrier} {ir : (hom w).carrier → (hom x).carrier}
    (h : IsLegExchange ι (hom w).inCollar g (fun q => il (c q)) ir ψ)
    {il' : BordismB.carrier S' → BordismB.carrier X'}
    {ir' : BordismB.carrier (K.bord h₁ hb w) → BordismB.carrier X'}
    {j : K.bord h₁ hb x ≅ X'} {Φ : CollarDiffeo (K.bord h₁ hb x) X'}
    (hj : j.hom = Class.ofDiffeo Φ) {χ : CollarDiffeo (K.bord h₁ h₁ s) S'}
    (kin : ∀ q, χ.toDiffeomorph (BordismB.inCollar (K.bord h₁ h₁ s) q) = BordismB.inCollar S' q)
    (kout : ∀ q,
      χ.toDiffeomorph (BordismB.outCollar (K.bord h₁ h₁ s) q) = BordismB.outCollar S' q)
    (a₁ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (il v)) =
      il' (χ.toDiffeomorph (K.bordEquiv h₁ h₁ s v)))
    (a₂ : ∀ v, Φ.toDiffeomorph (K.bordEquiv h₁ hb x (ir v)) = ir' (K.bordEquiv h₁ hb w v)) :
    ∃ (f : T₁.as.carrier → T₁.as.carrier)
      (c' : (Set.Icc (0 : ℝ) 1 × T₁.as.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
        S'.carrier)
      (ψ' : BordismB.carrier (K.bord h₁ hb w) → BordismB.carrier X'), IsProduct S' f c' ∧
        Class.IsMappingCylinder (K.forget h₁ hb β ≫ j.hom) ψ' ∧
        IsLegExchange (ι ∘ (K.bordEquiv h₁ hb w).symm) (BordismB.inCollar (K.bord h₁ hb w)) f
          (fun q => il' (c' q)) ir' ψ' := by
  rw [hj]
  subst h₁ hb
  obtain ⟨P, hP, e⟩ := hβ.exists_eq_ofDiffeo
  have hin' : ∀ q, χ.symm.toDiffeomorph (BordismB.inCollar S' q) = (hom s).inCollar q :=
    fun q => (congrArg χ.symm.toDiffeomorph (kin q)).symm.trans (χ.symm_apply_apply _)
  have hout' : ∀ q, χ.symm.toDiffeomorph (BordismB.outCollar S' q) = (hom s).outCollar q :=
    fun q => (congrArg χ.symm.toDiffeomorph (kout q)).symm.trans (χ.symm_apply_apply _)
  refine ⟨g, _, _, hc.of_collars χ.symm.toDiffeomorph χ.symm.preserves hin' hout', ?_,
    h.transfer (_root_.Equiv.refl _) (pointsEquiv Φ) (fun _ => rfl) (fun _ => rfl)
      (fun q => ?_) a₂⟩
  · change Class.IsMappingCylinder (Class.vcomp (hom₂ β) (Class.ofDiffeo Φ)) _
    rw [e]
    exact cast (congrArg₂ Class.IsMappingCylinder (Class.vcomp_ofDiffeo P Φ).symm
      (funext fun v => congrArg Φ.toDiffeomorph (hP v)))
      (Class.isMappingCylinder_ofDiffeo (P.trans Φ))
  · refine (a₁ (c q)).trans (congrArg il' ?_)
    refine (pointsEquiv χ.symm).injective ?_
    exact (χ.symm_apply_apply _).trans ((pointsEquiv χ.symm).apply_symm_apply _).symm

section Circle

variable {A : M.carrier} (hx : obj A = X)
  {m : M.monoidal.tensorObj A A ⟶ A} {u : M.monoidal.tensorUnit.unit ⟶ A}
  {ι : (hom m).carrier → ℂ} {κ : (hom u).carrier → ℂ}
  {α : M.monoidal.tensorHom m (𝟙 A) ≫ m ⟶
    M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : M.monoidal.tensorHom u (𝟙 A) ≫ m ⟶ M.monoidal.tensorUnit.lApp A}
  {r : M.monoidal.tensorHom (𝟙 A) u ≫ m ⟶ M.monoidal.tensorUnit.rApp A}
  {β : m ⟶ M.symmetric.braiding.bApp A A ≫ m} {θ : 𝟙 A ⟶ 𝟙 A}

/-- **Cells of the circle are forwarded to cells of the circle.** -/
theorem IsCircleCells.forget (h : K.IsCircleCells m ι κ α l r β θ) :
    let hm := K.obj_tensor_eq hx hx
    let hI := K.obj_unit_eq
    let cm := Iso.refl (K.bord hm hx m)
    let cu := Iso.refl (K.bord hI hx u)
    let i := K.idIso hx
    (BordismBicat.monoidalCells 1).IsCircleCells (K.bord hm hx m)
      (ι ∘ (K.bordEquiv hm hx m).symm) (κ ∘ (K.bordEquiv hI hx u).symm)
      ((K.compCmp (K.tensorCmp cm i) cm).inv ≫ K.forget (K.obj_tensor_eq hm hx) hx α ≫
        (K.compCmp (K.assocCmp hx hx hx) (K.compCmp (K.tensorCmp i cm) cm)).hom)
      ((K.compCmp (K.tensorCmp cu i) cm).inv ≫ K.forget (K.obj_tensor_eq hI hx) hx l ≫
        (K.leftUnitorCmp hx).hom)
      ((K.compCmp (K.tensorCmp i cu) cm).inv ≫ K.forget (K.obj_tensor_eq hx hI) hx r ≫
        (K.rightUnitorCmp hx).hom)
      (K.forget hm hx β ≫ (K.compCmp (K.braidCmp hx hx) cm).hom)
      (i.inv ≫ K.forget hx hx θ ≫ i.hom) := by
  intro hm hI cm cu i
  obtain ⟨hmod, hdisc, σ, δ, hσ, hδ, hα, hlc, hrc, ⟨g, c, ψ, hc, hψ, hleg⟩, hθ⟩ := h
  obtain ⟨φi, hφi, iin, iout⟩ := K.exists_idIso_ofDiffeo hx
  obtain ⟨φa, hφa, ain, aout⟩ := K.isStrict_assocCmp hx hx hx
  obtain ⟨φb, hφb, bin, bout⟩ := K.isStrict_braidCmp hx hx
  have hcm : cm.hom = Class.ofDiffeo (CollarDiffeo.refl _) := (Class.ofDiffeo_refl _).symm
  have hcu : cu.hom = Class.ofDiffeo (CollarDiffeo.refl _) := (Class.ofDiffeo_refl _).symm
  obtain ⟨P, hP, Pl, Pr⟩ := K.exists_tensorCmp_ofDiffeo hcm hφi
  obtain ⟨Q, hQ, Ql, Qr⟩ := K.exists_tensorCmp_ofDiffeo hφi hcm
  obtain ⟨D, hD, Dl, Dr⟩ := K.exists_tensorCmp_ofDiffeo hcu hφi
  obtain ⟨E, hE, El, Er⟩ := K.exists_tensorCmp_ofDiffeo hφi hcu
  obtain ⟨Φ, hΦ, Φl, Φr⟩ := K.exists_compCmp_ofDiffeo hP hcm
  obtain ⟨U, hU, Ul, Ur⟩ := K.exists_compCmp_ofDiffeo hQ hcm
  obtain ⟨Ψ, hΨ, Ψl, Ψr⟩ := K.exists_compCmp_ofDiffeo hφa hU
  obtain ⟨G, hG, Gl, Gr⟩ := K.exists_compCmp_ofDiffeo hD hcm
  obtain ⟨H, hH, Hl, Hr⟩ := K.exists_compCmp_ofDiffeo hE hcm
  obtain ⟨B, hB, Bl, Br⟩ := K.exists_compCmp_ofDiffeo hφb hcm
  have hC : ∀ t, IsFibrewise t → IsFibrewise _ := fun t ht => K.isFibrewise_read φi iin iout ht
  refine ⟨K.isPantsModel_bord hm hx hmod, K.isDiscModel_bord hI hx hdisc,
    K.bordEquiv hm hx m ∘ σ ∘ (K.bordEquiv hm hx m).symm,
    K.bordEquiv hI hx u ∘ δ ∘ (K.bordEquiv hI hx u).symm,
    fun p => by simp [hσ],
    fun p => (congrArg κ ((K.bordEquiv hI hx u).symm_apply_apply _)).trans (hδ _),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine K.forget_isAssociatorClass _ (K.obj_tensor_eq hx hm) hx hα hΦ hΨ
      (K.bordEquiv hm hx m) ((K.bordEquiv hx hx _).trans (pointsEquiv φi))
      ((K.bordEquiv _ _ _).trans (pointsEquiv P))
      ((K.bordEquiv _ _ _).trans (pointsEquiv Q))
      ((K.bordEquiv _ _ _).trans (pointsEquiv φa))
      ((K.bordEquiv _ _ _).trans (pointsEquiv U))
      (fun v => by simp) hC (fun t ht => K.isFibrewise_read φa ain aout ht)
      Φl Φr Pl Pr Ψl Ψr Ul Ur Ql Qr
  · exact K.forget_isUnitorClass _ hx hlc hG (K.isStrict_leftUnitorCmp hx) (K.bordEquiv hm hx m)
      (K.bordEquiv hI hx u)
      ((K.bordEquiv hx hx _).trans (pointsEquiv φi))
      ((K.bordEquiv _ _ _).trans (pointsEquiv D))
      (fun v => by simp) (fun v => congrArg (K.bordEquiv hI hx u ∘ δ)
        ((K.bordEquiv hI hx u).symm_apply_apply v).symm) hC Gl Gr Dl Dr
  · exact K.forget_isUnitorClass _ hx hrc hH (K.isStrict_rightUnitorCmp hx) (K.bordEquiv hm hx m)
      (K.bordEquiv hI hx u)
      ((K.bordEquiv hx hx _).trans (pointsEquiv φi))
      ((K.bordEquiv _ _ _).trans (pointsEquiv E))
      (fun v => by simp) (fun v => congrArg (K.bordEquiv hI hx u ∘ δ)
        ((K.bordEquiv hI hx u).symm_apply_apply v).symm) hC Hl Hr Er El
  · exact K.forget_isLegExchange hm hx hc hψ hleg hB bin bout Bl Br
  · exact K.forget_isDehnTwist hx hθ (K.isStrict_idIso hx)

end Circle

end MonoidalCells

end BordismB
