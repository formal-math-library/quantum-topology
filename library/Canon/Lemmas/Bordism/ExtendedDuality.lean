/-
The bent cylinder pairs the spaces of a theory on extended surfaces perfectly.
-/
import Canon.Bordism.Bend
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Duality in theories on extended surfaces

For a theory on extended surfaces the zigzag of the bent cylinders over a surface `S` has, as a
bordism, the class of a cylinder; whatever its weight, its map is invertible.  So the pairing
`V (-S) ⊗ V S → ℂ` of the bent cylinder of weight `0` is perfect and both spaces have finite
dimension.  No value of a Maslov index is needed.

## Main results

* `BordismB.ExtendedTQFTB.finiteDimensional_and_bijective_pairing`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory

noncomputable section

namespace BordismB.ExtendedTQFTB

open ClosedOrientedManifold

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) {S T U : ExtendedSurface}

/-- Extended bordisms of one class and one weight have one map. -/
theorem map_eq_of_mk_eq {W W' : ExtendedBordismB S T}
    (h : Hom.mk W.toBordismB = Hom.mk W'.toBordismB) (hw : W.weight = W'.weight) :
    Z.map W = Z.map W' := by
  obtain ⟨ψ, hψ, hi, ho⟩ := Hom.mk_eq_mk_iff.1 h
  exact Z.map_congr W W' ψ hψ hi ho hw

/-- Composable bordisms have a gluing, whose map is the composite for all weights on the pieces;
the weights enter through their sum, shifted by a number that depends on the bordisms alone. -/
theorem exists_shift (A : BordismB S.surface T.surface) (B : BordismB T.surface U.surface) :
    ∃ (X : BordismB S.surface U.surface) (c : ℤ),
      Hom.mk X = (Hom.mk A).comp (Hom.mk B) ∧
      ∀ a b : ℤ, Z.map (⟨X, a + b - c⟩ : ExtendedBordismB S U) =
        Z.map (⟨B, b⟩ : ExtendedBordismB T U) ∘ₗ Z.map (⟨A, a⟩ : ExtendedBordismB S T) := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing A B
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  exact ⟨X, β.maslovIndexB (A.pushLagrangian S.lagrangian) T.lagrangian
      (B.pullLagrangian U.lagrangian), (Hom.mk_comp_mk_eq_of_isGluing h).symm,
    fun a b => Z.map_gluing ⟨A, a⟩ ⟨B, b⟩ _ j₁ j₂ ⟨h, β, hβ, rfl⟩⟩

/-- An extended bordism in the class of a composite acts, for a suitable weight of the second
piece, as the composite. -/
theorem exists_weight (A : BordismB S.surface T.surface) (B : BordismB T.surface U.surface)
    (a : ℤ) {W : ExtendedBordismB S U}
    (h : Hom.mk W.toBordismB = (Hom.mk A).comp (Hom.mk B)) :
    ∃ b : ℤ, Z.map W = Z.map (⟨B, b⟩ : ExtendedBordismB T U) ∘ₗ
      Z.map (⟨A, a⟩ : ExtendedBordismB S T) := by
  obtain ⟨X, c, hX, hc⟩ := Z.exists_shift A B
  refine ⟨W.weight - a + c, ?_⟩
  rw [← hc]
  exact Z.map_eq_of_mk_eq (h.trans hX.symm) (by show W.weight = _; ring)

/-- A composite of extended bordisms is the map of one in the composite class. -/
theorem exists_comp (W₁ : ExtendedBordismB S T) (W₂ : ExtendedBordismB T U) :
    ∃ X : ExtendedBordismB S U,
      Hom.mk X.toBordismB = (Hom.mk W₁.toBordismB).comp (Hom.mk W₂.toBordismB) ∧
      Z.map X = Z.map W₂ ∘ₗ Z.map W₁ := by
  obtain ⟨X, c, hX, hc⟩ := Z.exists_shift W₁.toBordismB W₂.toBordismB
  exact ⟨⟨X, W₁.weight + W₂.weight - c⟩, hX, hc _ _⟩

/-- The map of a cylinder of any weight is inverted by that of a cylinder of another weight. -/
theorem exists_cylinder_inverse (n : ℤ) : ∃ m : ℤ,
    (∀ v, Z.map (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S)
      (Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S) v) = v) ∧
    ∀ v, Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S)
      (Z.map (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S) v) = v := by
  obtain ⟨X, c, hX, hc⟩ := Z.exists_shift (S := S) (T := S) (U := S) (cylinder S.surface)
    (cylinder S.surface)
  have hX' : Hom.mk X = Hom.mk (cylinder S.surface) := hX.trans (Hom.id_comp _)
  have hid : ∀ a b : ℤ, a + b - c = 0 → ∀ v,
      Z.map (⟨cylinder S.surface, b⟩ : ExtendedBordismB S S)
        (Z.map (⟨cylinder S.surface, a⟩ : ExtendedBordismB S S) v) = v := fun a b h v => by
    have e := hc a b
    have e' := (Z.map_eq_of_mk_eq (W := (⟨X, 0⟩ : ExtendedBordismB S S))
      (W' := ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) hX' rfl).trans
      (Z.map_cylinder S)
    rw [h, e'] at e
    exact (LinearMap.congr_fun e v).symm
  exact ⟨c - n, hid n (c - n) (by ring), hid (c - n) n (by ring)⟩

/-- An extended bordism in the class of a cylinder, of any weight, acts bijectively. -/
theorem bijective_map_of_cylinder (n : ℤ) :
    Function.Bijective (Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S)) := by
  obtain ⟨m, h₁, h₂⟩ := Z.exists_cylinder_inverse n
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- An extended bordism in the class of a mapping cylinder acts, after that mapping cylinder, as
a cylinder of some weight. -/
theorem exists_cylinder_comp {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) {W : ExtendedBordismB S T}
    (h : Hom.mk W.toBordismB = Hom.ofDiffeo f hf) :
    ∃ n : ℤ, Z.map W = Z.map (⟨cylinder T.surface, n⟩ : ExtendedBordismB T T) ∘ₗ
      Z.map (ExtendedBordismB.mappingCylinder f hf) := by
  have h' : Hom.mk W.toBordismB = (Hom.mk ((cylinder T.surface).relabelIn f hf)).comp
      (Hom.mk (cylinder T.surface)) :=
    (h.trans (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf))).trans (Hom.comp_id _).symm
  exact Z.exists_weight ((cylinder T.surface).relabelIn f hf) (cylinder T.surface) 0 h'

/-- An extended bordism in the class of a mapping cylinder acts bijectively after that mapping
cylinder. -/
theorem exists_bijective_comp {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) {W : ExtendedBordismB S T}
    (h : Hom.mk W.toBordismB = Hom.ofDiffeo f hf) :
    ∃ g : V T →ₗ[ℂ] V T, Function.Bijective g ∧
      Z.map W = g ∘ₗ Z.map (ExtendedBordismB.mappingCylinder f hf) := by
  obtain ⟨n, hn⟩ := Z.exists_cylinder_comp hf h
  exact ⟨_, Z.bijective_map_of_cylinder n, hn⟩

/-- The class of a mapping cylinder. -/
theorem mk_mappingCylinder_toBordismB {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    Hom.mk (ExtendedBordismB.mappingCylinder f hf).toBordismB = Hom.ofDiffeo f hf :=
  (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm

variable (S)

/-- The extended surface with the opposite orientation and the same subspace. -/
abbrev opposite : ExtendedSurface :=
  ⟨S.surface.reverse, S.lagrangian, S.isLagrangian.reverse⟩

/-- The pairing of the bent cylinder of weight `0`. -/
def bentPairing : V (opposite S) →ₗ[ℂ] V S →ₗ[ℂ] ℂ :=
  TensorProduct.curry (Z.unit.toLinearMap ∘ₗ
    Z.map (⟨(cylinder S.surface).bendOut, 0⟩ :
      ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty) ∘ₗ
    (Z.tensor (opposite S) S).toLinearMap)

/-- The vector of the bent cylinder from the empty surface to `S ⊔ -S`. -/
def bentVector : V S ⊗[ℂ] V (opposite S) :=
  (Z.tensor S (opposite S)).symm
    (Z.map (⟨(cylinder S.surface).bendIn, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S))) (Z.unit.symm 1))

/-- The first zigzag: contracting the bent vector with a vector of `V S` is the map of a cylinder
of some weight. -/
theorem exists_cylinder_zigzag : ∃ n : ℤ,
    ∀ x, Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S) x =
      TensorProduct.lift ((LinearMap.lsmul ℂ (V S)).flip.compl₂
      ((Z.bentPairing S).flip x)) (Z.bentVector S) := by
  let cyl := ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  let α := ExtendedBordismB.mappingCylinder (S := (S.sum (opposite S)).sum S)
    (S' := S.sum ((opposite S).sum S)) (sumAssoc S.surface S.surface.reverse S.surface)
    (preserves_sumAssoc S.surface S.surface.reverse S.surface)
  let ρ := ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
    (sumEmpty S.surface) (preserves_sumEmpty S.surface)
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp α (cyl.sum ev)
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp (coev.sum cyl) X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp X₂ ρ
  have hcl : Hom.mk X₃.toBordismB =
      Hom.ofDiffeo (emptySum S.surface) (preserves_emptySum S.surface) := by
    have eα : Hom.mk α.toBordismB = Hom.ofDiffeo (sumAssoc S.surface S.surface.reverse S.surface)
        (preserves_sumAssoc S.surface S.surface.reverse S.surface) :=
      mk_mappingCylinder_toBordismB _
    have eρ : Hom.mk ρ.toBordismB = Hom.ofDiffeo (sumEmpty S.surface)
        (preserves_sumEmpty S.surface) := mk_mappingCylinder_toBordismB _
    rw [hX₃, hX₂, hX₁, eα, eρ]
    refine (congrArg (fun φ => Hom.comp φ _) (Hom.zigzag S.surface)).trans ?_
    rw [Hom.comp_assoc]
    refine Eq.trans (congrArg _ ?_) (Hom.comp_id _)
    exact (isoOfDiffeo (sumEmpty S.surface) (preserves_sumEmpty S.surface)).inv_hom_id
  obtain ⟨n, hgX⟩ := Z.exists_cylinder_comp _ hcl
  refine ⟨n, fun x => ?_⟩
  set g := Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S)
  have hgx : g x = Z.map ρ (Z.map (cyl.sum ev) (Z.map α (Z.map (coev.sum cyl)
      (Z.tensor ExtendedSurface.empty S (Z.unit.symm 1 ⊗ₜ[ℂ] x))))) := by
    have e := LinearMap.congr_fun (hgX.symm.trans h₃)
      (Z.tensor ExtendedSurface.empty S (Z.unit.symm 1 ⊗ₜ[ℂ] x))
    rw [h₂, h₁] at e
    simp only [LinearMap.comp_apply] at e
    rw [Z.map_leftUnitor, LinearEquiv.apply_symm_apply, one_smul] at e
    exact e
  have hcyl : ∀ v, Z.map cyl v = v := LinearMap.congr_fun (Z.map_cylinder S)
  rw [hgx, Z.map_sum, hcyl,
    show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm]
  induction Z.bentVector S using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine (congrArg (fun v => Z.map ρ (Z.map (cyl.sum ev) v))
      (Z.map_associator S (opposite S) S a b x)).trans ?_
    refine (congrArg (Z.map ρ) (Z.map_sum cyl ev _ _)).trans ?_
    refine (Z.map_rightUnitor S _ _).trans ?_
    rw [hcyl]
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

/-- Contracting the bent vector with a vector of `V S` is bijective. -/
theorem bijective_zigzag : ∃ g : V S →ₗ[ℂ] V S, Function.Bijective g ∧
    ∀ x, g x = TensorProduct.lift ((LinearMap.lsmul ℂ (V S)).flip.compl₂
      ((Z.bentPairing S).flip x)) (Z.bentVector S) := by
  obtain ⟨n, hn⟩ := Z.exists_cylinder_zigzag S
  exact ⟨_, Z.bijective_map_of_cylinder n, hn⟩

/-- A mapping cylinder has a left inverse in the class of the inverse diffeomorphism. -/
theorem exists_inverse {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ W : ExtendedBordismB T S, Hom.mk W.toBordismB = Hom.ofDiffeo f.symm (preserves_symm f hf) ∧
      ∀ v, Z.map W (Z.map (ExtendedBordismB.mappingCylinder f hf) v) = v := by
  obtain ⟨X, c, hX, hc⟩ := Z.exists_shift (S := S) (T := T) (U := S)
    ((cylinder T.surface).relabelIn f hf)
    ((cylinder S.surface).relabelIn f.symm (preserves_symm f hf))
  refine ⟨⟨_, c⟩, (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f.symm _)).symm,
    fun v => ?_⟩
  have hX' : Hom.mk X = Hom.mk (cylinder S.surface) := by
    rw [hX, ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f.symm (preserves_symm f hf))]
    exact (isoOfDiffeo f hf).hom_inv_id
  have e := hc 0 c
  have e' := (Z.map_eq_of_mk_eq (W := (⟨X, 0⟩ : ExtendedBordismB S S))
    (W' := ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) hX' rfl).trans
    (Z.map_cylinder S)
  rw [show (0 : ℤ) + c - c = 0 by ring, e'] at e
  exact (LinearMap.congr_fun e v).symm

/-- The second zigzag: contracting the bent vector with a vector of `V (-S)` is bijective. -/
theorem bijective_zigzag_opposite : ∃ g : V (opposite S) →ₗ[ℂ] V (opposite S),
    Function.Bijective g ∧
    ∀ y, g y = TensorProduct.lift ((LinearMap.lsmul ℂ (V (opposite S))).comp
      (Z.bentPairing S y)) (Z.bentVector S) := by
  let cyl := ExtendedBordismB.cylinder S.surface.reverse (opposite S).isLagrangian
    (opposite S).isLagrangian
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  obtain ⟨α, eα, hα⟩ := Z.exists_inverse (S := ((opposite S).sum S).sum (opposite S))
    (T := (opposite S).sum (S.sum (opposite S)))
    (preserves_sumAssoc S.surface.reverse S.surface S.surface.reverse)
  obtain ⟨ρ', eρ', hρ'⟩ := Z.exists_inverse (S := (opposite S).sum ExtendedSurface.empty)
    (T := opposite S) (preserves_sumEmpty S.surface.reverse)
  let lu := ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum (opposite S))
    (S' := opposite S) (emptySum S.surface.reverse) (preserves_emptySum S.surface.reverse)
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp α (ev.sum cyl)
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp (cyl.sum coev) X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp X₂ lu
  have hcl : Hom.mk X₃.toBordismB =
      Hom.ofDiffeo (sumEmpty S.surface.reverse) (preserves_sumEmpty S.surface.reverse) := by
    have elu : Hom.mk lu.toBordismB = Hom.ofDiffeo (emptySum S.surface.reverse)
        (preserves_emptySum S.surface.reverse) := mk_mappingCylinder_toBordismB _
    rw [hX₃, hX₂, hX₁, eα, elu]
    refine (congrArg (fun φ => Hom.comp φ _) (Hom.zigzag_mate S.surface)).trans ?_
    rw [Hom.comp_assoc]
    refine Eq.trans (congrArg _ ?_) (Hom.comp_id _)
    exact (isoOfDiffeo (emptySum S.surface.reverse)
      (preserves_emptySum S.surface.reverse)).inv_hom_id
  obtain ⟨g, hg, hgX⟩ := Z.exists_bijective_comp _ hcl
  refine ⟨g, hg, fun y => ?_⟩
  have hgy : g y = Z.map lu (Z.map (ev.sum cyl) (Z.map α (Z.map (cyl.sum coev)
      (Z.tensor (opposite S) ExtendedSurface.empty (y ⊗ₜ[ℂ] Z.unit.symm 1))))) := by
    have e := LinearMap.congr_fun (hgX.symm.trans h₃)
      (Z.tensor (opposite S) ExtendedSurface.empty (y ⊗ₜ[ℂ] Z.unit.symm 1))
    rw [h₂, h₁] at e
    simp only [LinearMap.comp_apply] at e
    rw [Z.map_rightUnitor, LinearEquiv.apply_symm_apply, one_smul] at e
    exact e
  have hcyl : ∀ v, Z.map cyl v = v := LinearMap.congr_fun (Z.map_cylinder (opposite S))
  rw [hgy, Z.map_sum, hcyl,
    show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm]
  induction Z.bentVector S using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [← Z.map_associator (opposite S) S (opposite S) y a b]
    refine (congrArg (fun v => Z.map lu (Z.map (ev.sum cyl) v)) (hα _)).trans ?_
    refine (congrArg (Z.map lu) (Z.map_sum ev cyl _ _)).trans ?_
    refine (Z.map_leftUnitor (opposite S) _ _).trans ?_
    rw [hcyl]
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]

/-- **Duality holds in every theory on extended surfaces**: the spaces have finite dimension and
the bent cylinder of weight `0` pairs `V (-S)` perfectly with `V S`. -/
theorem finiteDimensional_and_bijective_pairing :
    FiniteDimensional ℂ (V S) ∧ Function.Bijective (Z.bentPairing S) := by
  classical
  obtain ⟨g, hg, hgx⟩ := Z.bijective_zigzag S
  obtain ⟨g', hg', hgy⟩ := Z.bijective_zigzag_opposite S
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (Z.bentVector S)
  have ex : ∀ x, g x = ∑ i ∈ F, Z.bentPairing S i.2 x • i.1 := fun x => by
    rw [hgx, hF, _root_.map_sum]
    rfl
  have ey : ∀ y, g' y = ∑ i ∈ F, Z.bentPairing S y i.1 • i.2 := fun y => by
    rw [hgy, hF, _root_.map_sum]
    rfl
  have : FiniteDimensional ℂ (V S) := ⟨by
    refine ⟨F.image Prod.fst, eq_top_iff.2 fun v _ => ?_⟩
    obtain ⟨x, rfl⟩ := hg.2 v
    rw [ex]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hi))⟩
  have : FiniteDimensional ℂ (V (opposite S)) := ⟨by
    refine ⟨F.image Prod.snd, eq_top_iff.2 fun v _ => ?_⟩
    obtain ⟨y, rfl⟩ := hg'.2 v
    rw [ey]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem Prod.snd hi))⟩
  have hl : Function.Injective (Z.bentPairing S) :=
    (injective_iff_map_eq_zero _).2 fun y hy =>
      (injective_iff_map_eq_zero _).1 hg'.1 y (by simp [ey, hy])
  have hr : Function.Injective (Z.bentPairing S).flip :=
    (injective_iff_map_eq_zero _).2 fun x hx =>
      (injective_iff_map_eq_zero _).1 hg.1 x (by
        rw [ex]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show Z.bentPairing S i.2 x = 0 from LinearMap.congr_fun hx i.2, zero_smul])
  have e₁ := LinearMap.finrank_le_finrank_of_injective hl
  have e₂ := LinearMap.finrank_le_finrank_of_injective hr
  rw [Subspace.dual_finrank_eq] at e₁ e₂
  exact ⟨inferInstance, hl, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 hl)⟩

end BordismB.ExtendedTQFTB
