/-
The product of the pants is natural.
-/
import Canon.Lemmas.CGP.GluingAssociative
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.MiddleExchangeUnion
import Canon.Lemmas.CGP.PantsProductExists
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.VectorEq

/-!
# Naturality of the product of the pants

Let `M` and `M'` be decorated cobordisms between decorated surfaces of any genus.  The
map of `(M ⊔ M') ⊔ Id` after `P^⊔_{(k,l)}` is `P^⊔_{(k,l)}` after the maps of `M ⊔ Id` and
`M' ⊔ Id`: on the vectors of fillings both sides are gluings of one filling with
`(Id ∘ (M ⊔ M')) ⊔ (Id ∘ P)`, as gluing is associative and commutes with disjoint unions.

## Main results

* `CGP.IsPantsProduct.naturality`: equation (21) in one pair of degrees.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' T T' : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}

/-- **Naturality of `P^⊔_{(k,l)}`**, for decorated surfaces of every genus. -/
theorem IsPantsProduct.naturality
    {p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p)
    {p' : StateSpace r (S'.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T'.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S'.sum T').sum (sphere r j))}
    (hp' : IsPantsProduct S' T' k l j h p')
    {M : DecoratedCobordism S S'} {M' : DecoratedCobordism T T'}
    {MM : DecoratedCobordism (S.sum T) (S'.sum T')} (hMM : M.IsDisjointUnion M' MM)
    {F : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (S'.sum (sphere r k))}
    (hF : ∀ I X, I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r k).surface.carrier ∞) →
      M.IsDisjointUnion I X → IsStateMap X F)
    {G : StateSpace r (T.sum (sphere r l)) →ₗ[ℂ] StateSpace r (T'.sum (sphere r l))}
    (hG : ∀ I X, I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r l).surface.carrier ∞) →
      M'.IsDisjointUnion I X → IsStateMap X G)
    {H : StateSpace r ((S.sum T).sum (sphere r j)) →ₗ[ℂ]
      StateSpace r ((S'.sum T').sum (sphere r j))}
    (hH : ∀ I X, I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r j).surface.carrier ∞) →
      MM.IsDisjointUnion I X → IsStateMap X H)
    (x : StateSpace r (S.sum (sphere r k))) (y : StateSpace r (T.sum (sphere r l))) :
    H (p x y) = p' (F x) (G y) := by
  suffices e : p.compr₂ H = p'.compl₁₂ F G from LinearMap.congr_fun₂ e x y
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W₁ => LinearMap.ext_ring ?_)
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W₂ => LinearMap.ext_ring ?_)
  obtain ⟨⟨E, hE⟩, W₁⟩ := W₁
  obtain ⟨⟨E', hE'⟩, W₂⟩ := W₂
  show H (p (StateSpace.of W₁) (StateSpace.of W₂)) =
    p' (F (StateSpace.of W₁)) (G (StateSpace.of W₂))
  obtain ⟨u, g₁, g₂, hu, -, hg₁, -, hg₂, hpu⟩ := hp
  obtain ⟨u', g₁', g₂', hu', -, hg₁', -, hg₂', hpu'⟩ := hp'
  -- right units, and the cylinders made of them
  obtain ⟨I, hI, hIu⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum T)
  obtain ⟨I', hI', hI'u⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S'.sum T')
  obtain ⟨Ij, hIj, hIju⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (sphere r j)
  obtain ⟨II, hII, hIIu⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right
    ((sphere r k).sum (sphere r l))
  obtain ⟨U, hU, hUu⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right
    ((S.sum T).sum ((sphere r k).sum (sphere r l)))
  obtain ⟨Ik, hIk⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r k)
  obtain ⟨Il, hIl⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r l)
  -- the cobordisms beside `M`, `M'` and the pants
  obtain ⟨MI, hMI⟩ := M.exists_isDisjointUnion Ik
  obtain ⟨MI', hMI'⟩ := M'.exists_isDisjointUnion Il
  obtain ⟨Z, hZ⟩ := MI.exists_isDisjointUnion MI'
  obtain ⟨V, hV⟩ := MM.exists_isDisjointUnion II
  obtain ⟨N, hN⟩ := MM.exists_isDisjointUnion Ij
  obtain ⟨P, hP⟩ := Pants.exists_isPants r k l j h
  obtain ⟨Q, hQ⟩ := I.exists_isDisjointUnion P
  obtain ⟨Q', hQ'⟩ := I'.exists_isDisjointUnion P
  obtain ⟨A, hA⟩ := I.exists_isGluing MM
  obtain ⟨B, hB⟩ := II.exists_isGluing P
  obtain ⟨C₁, hC₁⟩ := I.exists_isDisjointUnion B
  obtain ⟨C₂, hC₂⟩ := A.exists_isDisjointUnion B
  obtain ⟨C₃, hC₃⟩ := A.exists_isDisjointUnion II
  -- the two reorderings
  obtain ⟨R, hR, hRglue⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder
    (sumMiddleSwap S (sphere r k) T (sphere r l)) (preserves_sumMiddleSwap _ _ _ _)
    (DecoratedSurface.map_middleExchange_image_marks (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
    (DecoratedSurface.middleExchange_base_mem_range (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
    (DecoratedSurface.isPullbackOn_middleExchange (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
  obtain ⟨R', hR', hRglue'⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder
    (sumMiddleSwap S' (sphere r k) T' (sphere r l)) (preserves_sumMiddleSwap _ _ _ _)
    (DecoratedSurface.map_middleExchange_image_marks (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
    (DecoratedSurface.middleExchange_base_mem_range (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
    (DecoratedSurface.isPullbackOn_middleExchange (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl))
  -- the fillings
  obtain ⟨X, hX⟩ := W₁.exists_isDisjointUnion W₂
  obtain ⟨Y₁, hY₁⟩ := W₁.exists_isGluing MI
  obtain ⟨Y₂, hY₂⟩ := W₂.exists_isGluing MI'
  obtain ⟨X', hX'⟩ := Y₁.exists_isDisjointUnion Y₂
  have hXZ : X.IsGluing Z X' := hY₁.disjointUnion hY₂ hX hZ hX'
  have hXR := (hRglue _ X).2 (map_middleExchange_lagrangian _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  set XR := X.relabelOut _ _ _ _ _ with hXRdef
  have hXR' := (hRglue' _ X').2 (map_middleExchange_lagrangian _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  set XR' := X'.relabelOut _ _ _ _ _ with hXR'def
  obtain ⟨K, hK⟩ := XR.exists_isGluing Q
  obtain ⟨L, hL⟩ := K.exists_isGluing N
  obtain ⟨K', hK'⟩ := XR'.exists_isGluing Q'
  -- the middle exchange of `(M ⊔ Id) ⊔ (M' ⊔ Id)`
  have hXZ' := hXZ.assoc ((hRglue' _ Z).2 (map_middleExchange_lagrangian _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) hXR'
  obtain ⟨w, hw, hwL⟩ := hXZ'.relabel_middle
    (sumMiddleSwap S (sphere r k) T (sphere r l)).symm
    (preserves_symm _ (preserves_sumMiddleSwap _ _ _ _))
    (MarkedPoint.map_symm_image _ (DecoratedSurface.map_middleExchange_image_marks
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))
    (DecoratedSurface.symm_base_mem_range (DecoratedSurface.middleExchange_base_mem_range
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))
    (DecoratedSurface.isPullbackOn_symm
      (DecoratedSurface.middleExchange_base_mem_range (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl))
      (DecoratedSurface.map_middleExchange_image_marks (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl))
      (DecoratedSurface.isPullbackOn_middleExchange (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)))
  have hsymm (x : ((S.sum T).sum ((sphere r k).sum (sphere r l))).surface.carrier) y
      (h : sumMiddleSwap S (sphere r k) T (sphere r l) y = x) :
      (sumMiddleSwap S (sphere r k) T (sphere r l)).symm x = y :=
    h ▸ (sumMiddleSwap S (sphere r k) T (sphere r l)).symm_apply_apply y
  rw [hwL (map_middleExchange_lagrangian _ (fun _ => hsymm _ _ rfl) (fun _ => hsymm _ _ rfl)
    (fun _ => hsymm _ _ rfl) (fun _ => hsymm _ _ rfl))] at hw
  have hXV : XR.IsGluing V XR' := hMI.isGluing_middleExchange hMI' hZ hMM
    (hIk.isDisjointUnion_refl hIl hII) hV _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hw
  -- both sides are gluings of `XR` and `C₂`
  have hC : U.IsGluing Q C₁ :=
    (hIu _ I).disjointUnion hB (hI.isDisjointUnion_refl hII hU) hQ hC₁
  have hXC₁ : XR.IsGluing C₁ K := (hUu _ XR).assoc hC hK
  have hCN : C₁.IsGluing N C₂ := hA.disjointUnion (hIju _ B) hC₁ hN hC₂
  have hL' : XR.IsGluing C₂ L := hXC₁.assoc hCN hL
  have hUV : U.IsGluing V C₃ :=
    hA.disjointUnion (hIIu _ II) (hI.isDisjointUnion_refl hII hU) hV hC₃
  have hXC₃ : XR.IsGluing C₃ XR' := (hUu _ XR).assoc hUV hXV
  have hCQ : C₃.IsGluing Q' C₂ := (hI'u _ A).disjointUnion hB hC₃ hQ' hC₂
  have hK'' : XR.IsGluing C₂ K' := hXC₃.assoc hCQ hK'
  have := hE; have := hE'
  rw [hpu, hu E E' W₁ W₂ X hX, hg₁ R hR _ X XR hXR, hg₂ I P Q hI hP hQ _ XR K hK,
    hH Ij N hIj hN _ K L hL, hF Ik MI hIk hMI E W₁ Y₁ hY₁, hG Il MI' hIl hMI' E' W₂ Y₂ hY₂,
    hpu', hu' E E' Y₁ Y₂ X' hX', hg₁' R' hR' _ X' XR' hXR', hg₂' I' P Q' hI' hP hQ' _ XR' K' hK']
  exact (hL'.isDiffeomorphic hK'').mk_eq_mk

end CGP

end
