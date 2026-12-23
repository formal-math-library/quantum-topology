import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Canon.Lemmas.Checks.Soergel.ComplexEquivalence
import Canon.Soergel.Rouquier

/-!
# The complex of a chain map is its mapping cone

For a chain map `φ : F → G` of complexes of graded bimodules the complex `(F[1] → G)` of the library
is the mapping cone of `φ` in the sense of Mathlib
(`Checks.SoergelComplexes.exists_mappingCone_iso_cone`).
-/

open CategoryTheory MulOpposite Soergel Limits

noncomputable section

namespace Checks.SoergelComplexes

variable {k : Type} [CommRing k] {n : ℕ}

namespace GradedBimodule

/-- The direct sum of two graded bimodules. -/
def prod (M N : GradedBimodule k n) : GradedBimodule k n where
  carrier := M.carrier × N.carrier
  piece a := (M.piece a).prod (N.piece a)
  isInternal := Internal.isInternal_prod _ _ M.isInternal N.isInternal
  smul_mem hf hm := ⟨M.smul_mem hf hm.1, N.smul_mem hf hm.2⟩
  op_smul_mem hf hm := ⟨M.op_smul_mem hf hm.1, N.op_smul_mem hf hm.2⟩

/-- The direct sum of two graded bimodules with its projections and inclusions. -/
def bicone (M N : GradedBimodule k n) : BinaryBicone M N where
  pt := prod M N
  fst := ⟨AddMonoidHom.fst _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h.1⟩
  snd := ⟨AddMonoidHom.snd _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h.2⟩
  inl := ⟨AddMonoidHom.inl _ _, fun r _ => Prod.ext rfl (smul_zero r).symm,
    fun r _ => Prod.ext rfl (smul_zero (op r)).symm, fun _ _ h => ⟨h, zero_mem _⟩⟩
  inr := ⟨AddMonoidHom.inr _ _, fun r _ => Prod.ext (smul_zero r).symm rfl,
    fun r _ => Prod.ext (smul_zero (op r)).symm rfl, fun _ _ h => ⟨zero_mem _, h⟩⟩
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

instance : HasBinaryBiproducts (GradedBimodule k n) where
  has_binary_biproduct M N := hasBinaryBiproduct_of_total (bicone M N)
    (Subtype.ext (AddMonoidHom.ext fun m => Prod.ext (add_zero m.1) (zero_add m.2)))

end GradedBimodule

/-- A chain map from `M` to `N`, as a map on the shift `M[1]`. -/
def onShift {M N : BigradedComplex k n} (g : M ⟶ N) :
    (M.complex.shift 0 (-1)).carrier →ₗ[k] N.complex.carrier :=
  g.1

/-- A chain map of degree zero from `M` to `N` has degree one on the shift `M[1]`. -/
theorem isHom_onShift {M N : BigradedComplex k n} (g : M ⟶ N) :
    (M.complex.shift 0 (-1)).IsHom N.complex 1 (onShift g) :=
  ⟨g.2.1.1, g.2.1.2.1, fun a b m hm => by
    have h := g.2.1.2.2 _ _ m hm
    rwa [sub_zero, add_zero, sub_neg_eq_add] at h⟩

/-- A chain map from `M` to `N` anticommutes with the differentials of `M[1]` and `N`. -/
theorem d_comp_onShift {M N : BigradedComplex k n} (g : M ⟶ N) :
    N.complex.d ∘ₗ onShift g + onShift g ∘ₗ (M.complex.shift 0 (-1)).d = 0 := by
  refine LinearMap.ext fun m => ?_
  have h : g.1 (M.complex.d m) = N.complex.d (g.1 m) := LinearMap.congr_fun g.2.2 m
  change N.complex.d (g.1 m) + g.1 ((((-1 : ℤ).negOnePow : ℤ) : k) • M.complex.d m) = 0
  rw [map_smul, h]
  simp

/-- The complex `(M[1] → N)` of a chain map `g : M → N` of degree zero. -/
def coneOf {M N : BigradedComplex k n} (g : M ⟶ N) : BigradedComplex k n :=
  ⟨BimoduleComplex.cone (M.complex.shift 0 (-1)) N.complex (onShift g) (isHom_onShift g)
    (d_comp_onShift g)⟩

variable {F G : CochainComplex (GradedBimodule k n) ℤ} (φ : F ⟶ G)

open CochainComplex GradedBimodule

/-- The projection of the mapping cone to the shift of its source. -/
def coneFst : (DirectSum ℤ fun b => ((mappingCone φ).X b).carrier) →ₗ[k]
    DirectSum ℤ fun b => (F.X b).carrier :=
  DirectSum.toModule k ℤ _ fun b => DirectSum.lof k ℤ (fun b => (F.X b).carrier) (b + 1) ∘ₗ
    linear ((mappingCone.fst φ).1.v b (b + 1) rfl)

/-- The projection to the shift of the source on an element of one of the terms. -/
theorem coneFst_lof {p q : ℤ} (h : p + 1 = q) (m : ((mappingCone φ).X p).carrier) :
    coneFst φ (DirectSum.lof k ℤ (fun b => ((mappingCone φ).X b).carrier) p m) =
      DirectSum.lof k ℤ (fun b => (F.X b).carrier) q
        (linear ((mappingCone.fst φ).1.v p q h) m) := by
  subst h
  rw [coneFst, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The projection of the mapping cone to its target. -/
def coneSnd : (DirectSum ℤ fun b => ((mappingCone φ).X b).carrier) →ₗ[k]
    DirectSum ℤ fun b => (G.X b).carrier :=
  DirectSum.lmap fun b => linear ((mappingCone.snd φ).v b b (add_zero b))

/-- The inclusion of the shift of the source into the mapping cone. -/
def coneInl : (DirectSum ℤ fun b => (F.X b).carrier) →ₗ[k]
    DirectSum ℤ fun b => ((mappingCone φ).X b).carrier :=
  DirectSum.toModule k ℤ _ fun b =>
    DirectSum.lof k ℤ (fun b => ((mappingCone φ).X b).carrier) (b + -1) ∘ₗ
      linear ((mappingCone.inl φ).v b (b + -1) rfl)

/-- The inclusion of the shift of the source on an element of one of the terms. -/
theorem coneInl_lof {p q : ℤ} (h : p + -1 = q) (m : (F.X p).carrier) :
    coneInl φ (DirectSum.lof k ℤ (fun b => (F.X b).carrier) p m) =
      DirectSum.lof k ℤ (fun b => ((mappingCone φ).X b).carrier) q
        (linear ((mappingCone.inl φ).v p q h) m) := by
  subst h
  rw [coneInl, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The inclusion of the target into the mapping cone. -/
def coneInr : (DirectSum ℤ fun b => (G.X b).carrier) →ₗ[k]
    DirectSum ℤ fun b => ((mappingCone φ).X b).carrier :=
  DirectSum.lmap fun b => linear ((mappingCone.inr φ).f b)

/-- The projection to the target on an element of one of the terms. -/
theorem coneSnd_lof (b : ℤ) (m : ((mappingCone φ).X b).carrier) :
    coneSnd φ (DirectSum.lof k ℤ (fun b => ((mappingCone φ).X b).carrier) b m) =
      DirectSum.lof k ℤ (fun b => (G.X b).carrier) b
        (linear ((mappingCone.snd φ).v b b (add_zero b)) m) :=
  DirectSum.lmap_lof (fun b => linear ((mappingCone.snd φ).v b b (add_zero b))) b m

/-- The inclusion of the target on an element of one of the terms. -/
theorem coneInr_lof (b : ℤ) (m : (G.X b).carrier) :
    coneInr φ (DirectSum.lof k ℤ (fun b => (G.X b).carrier) b m) =
      DirectSum.lof k ℤ (fun b => ((mappingCone φ).X b).carrier) b
        (linear ((mappingCone.inr φ).f b) m) :=
  DirectSum.lmap_lof (fun b => linear ((mappingCone.inr φ).f b)) b m

/-- Two equal morphisms of graded bimodules have the same values. -/
theorem linear_congr {M N : GradedBimodule k n} {f g : M ⟶ N} (h : f = g) (m : M.carrier) :
    linear f m = linear g m := by
  rw [h]

/-- The shift of the source is a direct summand of the mapping cone. -/
theorem coneFst_comp_coneInl : coneFst φ ∘ₗ coneInl φ = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply]
  rw [coneInl_lof φ rfl, coneFst_lof φ (neg_add_cancel_right b 1)]
  exact congrArg _
    (linear_congr (mappingCone.inl_v_fst_v φ b (b + -1) (neg_add_cancel_right b 1)) m)

/-- The projection to the target vanishes on the shift of the source. -/
theorem coneSnd_comp_coneInl : coneSnd φ ∘ₗ coneInl φ = 0 := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply]
  rw [coneInl_lof φ rfl, coneSnd_lof]
  exact (congrArg _ (linear_congr (mappingCone.inl_v_snd_v φ b (b + -1) rfl) m)).trans (map_zero _)

/-- The projection to the shift of the source vanishes on the target. -/
theorem coneFst_comp_coneInr : coneFst φ ∘ₗ coneInr φ = 0 := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply]
  rw [coneInr_lof, coneFst_lof φ rfl]
  exact (congrArg _ (linear_congr (mappingCone.inr_f_fst_v φ b (b + 1) rfl) m)).trans (map_zero _)

/-- The target is a direct summand of the mapping cone. -/
theorem coneSnd_comp_coneInr : coneSnd φ ∘ₗ coneInr φ = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply]
  rw [coneInr_lof, coneSnd_lof]
  exact congrArg _ (linear_congr (mappingCone.inr_f_snd_v φ b) m)

/-- The mapping cone is the sum of its two summands. -/
theorem coneInl_comp_coneFst_add :
    coneInl φ ∘ₗ coneFst φ + coneInr φ ∘ₗ coneSnd φ = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [coneFst_lof φ rfl, coneInl_lof φ (add_neg_cancel_right b 1), coneSnd_lof, coneInr_lof,
    ← map_add]
  exact congrArg _ (linear_congr (mappingCone.id_X φ b (b + 1) rfl) m)

/-- The mapping cone as the direct sum of the shift of its source and of its target. -/
def coneEquiv : (DirectSum ℤ fun b => ((mappingCone φ).X b).carrier) ≃ₗ[k]
    (DirectSum ℤ fun b => (F.X b).carrier) × DirectSum ℤ fun b => (G.X b).carrier :=
  LinearEquiv.ofLinearMap ((coneFst φ).prod (coneSnd φ)) ((coneInl φ).coprod (coneInr φ))
    (LinearMap.prod_ext
      (by rw [LinearMap.comp_assoc, LinearMap.coprod_inl]
          exact LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun (coneFst_comp_coneInl φ) x)
            (LinearMap.congr_fun (coneSnd_comp_coneInl φ) x))
      (by rw [LinearMap.comp_assoc, LinearMap.coprod_inr]
          exact LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun (coneFst_comp_coneInr φ) x)
            (LinearMap.congr_fun (coneSnd_comp_coneInr φ) x)))
    (LinearMap.ext fun m => LinearMap.congr_fun (coneInl_comp_coneFst_add φ) m)

/-- The component of the differential in the shift of the source. -/
theorem coneFst_comp_d : coneFst φ ∘ₗ totalD (mappingCone φ) = -(totalD F ∘ₗ coneFst φ) := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  rw [totalD_lof, coneFst_lof φ rfl, coneFst_lof φ rfl, totalD_lof, ← map_neg]
  exact congrArg _ (linear_congr (mappingCone.d_fst_v φ b (b + 1) (b + 1 + 1) rfl rfl) m)

/-- The component of the differential in the target. -/
theorem coneSnd_comp_d : coneSnd φ ∘ₗ totalD (mappingCone φ) =
    DirectSum.lmap (fun b => linear (φ.f b)) ∘ₗ coneFst φ + totalD G ∘ₗ coneSnd φ := by
  refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [totalD_lof, coneSnd_lof, coneFst_lof φ rfl, DirectSum.lmap_lof, coneSnd_lof, totalD_lof,
    ← map_add]
  exact congrArg _ (linear_congr (mappingCone.d_snd_v φ b (b + 1) rfl) m)

/-- The projections of the mapping cone commute with the families of linear maps that the
morphisms of graded bimodules respect. -/
theorem coneEquiv_lmap (x : ∀ M : GradedBimodule k n, M.carrier →ₗ[k] M.carrier)
    (hx : ∀ {M N : GradedBimodule k n} (f : M ⟶ N) (m : M.carrier),
      linear f (x M m) = x N (linear f m))
    (m : DirectSum ℤ fun b => ((mappingCone φ).X b).carrier) :
    coneEquiv φ (DirectSum.lmap (fun b => x ((mappingCone φ).X b)) m) =
      (DirectSum.lmap (fun b => x (F.X b)) (coneFst φ m),
        DirectSum.lmap (fun b => x (G.X b)) (coneSnd φ m)) := by
  refine Prod.ext (LinearMap.congr_fun (f := coneFst φ ∘ₗ DirectSum.lmap fun b => x _)
    (g := DirectSum.lmap (fun b => x _) ∘ₗ coneFst φ) ?_ m)
    (LinearMap.congr_fun (f := coneSnd φ ∘ₗ DirectSum.lmap fun b => x _)
      (g := DirectSum.lmap (fun b => x _) ∘ₗ coneSnd φ) ?_ m)
  · refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply]
    rw [DirectSum.lmap_lof, coneFst_lof φ rfl, coneFst_lof φ rfl, DirectSum.lmap_lof, hx]
  · refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply]
    rw [DirectSum.lmap_lof, coneSnd_lof, coneSnd_lof, DirectSum.lmap_lof, hx]

/-- The bidegree of an element of the mapping cone is that of its two components. -/
theorem mem_total_mappingCone_piece_iff (a b : ℤ)
    (m : DirectSum ℤ fun b => ((mappingCone φ).X b).carrier) :
    m ∈ (total (mappingCone φ)).piece a b ↔
      coneFst φ m ∈ (total F).piece (a - 0) (b - -1) ∧ coneSnd φ m ∈ (total G).piece a b := by
  rw [sub_zero, sub_neg_eq_add]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [coneFst_lof φ rfl, coneSnd_lof]
    exact ⟨⟨_, ((mappingCone.fst φ).1.v b (b + 1) rfl).2.2.2 a v hv, rfl⟩,
      ⟨_, ((mappingCone.snd φ).v b b (add_zero b)).2.2.2 a v hv, rfl⟩⟩
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    have h := LinearMap.congr_fun (coneInl_comp_coneFst_add φ) m
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [← h1, ← h2, coneInl_lof φ (add_neg_cancel_right b 1), coneInr_lof, ← map_add] at h
    exact ⟨_, add_mem (((mappingCone.inl φ).v (b + 1) b (add_neg_cancel_right b 1)).2.2.2 a x hx)
      (((mappingCone.inr φ).f b).2.2.2 a y hy), h⟩

/-- The direct sum of the terms of the mapping cone of Mathlib is the complex `(F[1] → G)`. -/
def totalMappingConeIso :
    (totalFunctor k n).obj (mappingCone φ) ≅ coneOf ((totalFunctor k n).map φ) :=
  BigradedComplex.isoMk (M := ⟨total (mappingCone φ)⟩) (N := coneOf ((totalFunctor k n).map φ))
    (coneEquiv φ)
    (fun i => coneEquiv_lmap φ (fun M => M.mulLeft i)
      fun f => LinearMap.congr_fun (linear_mulLeft f i))
    (fun i => coneEquiv_lmap φ (fun M => M.mulRight i)
      fun f => LinearMap.congr_fun (linear_mulRight f i))
    (mem_total_mappingCone_piece_iff φ)
    fun m => Prod.ext (by
      refine (LinearMap.congr_fun (coneFst_comp_d φ) m).trans ?_
      change -totalD F (coneFst φ m) = (((-1 : ℤ).negOnePow : ℤ) : k) • totalD F (coneFst φ m)
      simp) (LinearMap.congr_fun (coneSnd_comp_d φ) m)

/-- **The complex `(F[1] → G)` of a chain map is its mapping cone** in the sense of Mathlib. -/
theorem exists_mappingCone_iso_cone :
    ∃ hf hd, Nonempty ((totalFunctor k n).obj (mappingCone φ) ≅
      ⟨((total F).shift 0 (-1)).cone (total G) ((totalFunctor k n).map φ).1 hf hd⟩) :=
  ⟨isHom_onShift ((totalFunctor k n).map φ), d_comp_onShift ((totalFunctor k n).map φ),
    ⟨totalMappingConeIso φ⟩⟩

end Checks.SoergelComplexes
