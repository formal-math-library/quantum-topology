import Canon.Lemmas.Algebra.SimplicialModules.Columns
import Canon.Lemmas.Algebra.SimplicialModules.CoverReplacement
import Canon.Lemmas.Algebra.SimplicialModules.SmulHom
import Canon.Lemmas.Algebra.SimplicialModules.WhiskerLeft

/-!
# Base change along an equivalence of simplicial rings

Let `η` be a map from the ring to a module over a simplicial ring that is bijective on total
homology.  Tensoring with a module that is semifree at every level keeps this, also when the
target is not flat.  So base change of such modules along a map of simplicial rings that is
bijective on homology does nothing on total homology.

## Main definitions and results

* `SimplicialDifferential.isTotalEquiv_of_surjective`: surjections with acyclic kernels.
* `SimplicialDifferential.IsTotalEquiv.whiskerLeft_unit`.
* `SimplicialDifferential.ringUnit v`, `IsTotalEquiv.of_baseChange`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct PresheafOfModules Limits

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- A map surjective at every level, each cycle of whose kernel is a boundary in the kernel, is
bijective on total homology. -/
theorem isTotalEquiv_of_surjective (f : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (hd : d ≫ d = 0)
    (hd' : d' ≫ d' = 0) (hf : d ≫ f = f ≫ d') (hs : ∀ n, Function.Surjective (f.app n))
    (hker : ∀ n x, f.app n x = 0 → d.app n x = 0 → ∃ y, f.app n y = 0 ∧ d.app n y = x) :
    IsTotalEquiv f d d' := by
  refine (exact_totalMap_coneMap_iff f d d' hd hd' hf).1 (exact_totalMap_of_exact _ fun n => ?_)
  rintro ⟨x, y⟩
  constructor
  · intro h
    rw [coneMap_app] at h
    have hx : d.app n x = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    have hy : f.app n x + d'.app n y = 0 := congrArg Prod.snd h
    obtain ⟨a, rfl⟩ := hs n y
    obtain ⟨w, hw, hdw⟩ := hker n (x + d.app n a)
      (by rw [map_add]; exact (congrArg (f.app n x + ·) (app_congr hf n a)).trans hy)
      (by rw [map_add, hx, zero_add]; exact app_congr hd n a)
    refine ⟨(a - w, 0), (coneMap_app f d d' n (a - w) 0).trans (Prod.ext ?_ ?_)⟩
    · change -d.app n (a - w) = x
      rw [map_sub, hdw, neg_sub, add_sub_cancel_right]
    · change f.app n (a - w) + d'.app n 0 = f.app n a
      rw [map_sub, hw, sub_zero, map_zero, add_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact app_congr (coneMap_comp_self f d d' hd hd' hf) n z

/-- The ring with zero differential is semifree at every level. -/
theorem isLevelwiseSemifree_unit :
    IsLevelwiseSemifree (0 : 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ _)
      (𝟙 _) :=
  ⟨comp_zero, Category.id_comp _, by simp, fun n => ⟨PUnit,
    Module.Basis.singleton PUnit (A.obj n), fun _ => 0, fun _ =>
      ⟨Submodule.zero_mem _, Or.inl rfl⟩⟩⟩

variable {d e : K ⟶ K}

/-- **Tensoring with a semifree module keeps an equivalence out of the ring.** -/
theorem IsTotalEquiv.whiskerLeft_unit (hK : IsLevelwiseSemifree d e)
    (η : 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ M)
    (h : IsTotalEquiv η 0 0) : IsTotalEquiv (K ◁ η) (d ▷ _) (d ▷ M) := by
  obtain ⟨s, hsπ, hsP, hsd⟩ := exists_lift_coverProj M η
  let F := coverReplacement M
  let π := coverProj M
  let δ := coverDiff M
  have hπδ : δ ≫ π = π ≫ 0 := (coverDiff_comp_coverProj M).trans comp_zero.symm
  have hπ : IsTotalEquiv π δ 0 :=
    isTotalEquiv_of_surjective π δ 0 (coverDiff_comp_self M) comp_zero hπδ
      (surjective_coverProj M) (exists_kernel_coverProj_boundary M)
  have hs : IsTotalEquiv s 0 δ := IsHomologyEquiv.of_comp_right
    (totalHom_totalMap _ s 0 δ (zero_comp.trans hsd.symm)) (totalHom_totalMap _ π δ 0 hπδ) hπ
    (by rw [← totalHom_comp, hsπ]; exact h)
  have hs' : IsTotalEquiv (K ◁ s) (d ▷ _ + e ⊗ₘ 0) (d ▷ F + e ⊗ₘ δ) :=
    IsTotalEquiv.whiskerLeft hK.d_d hK.e_e hK.e_d isLevelwiseSemifree_unit
      (isLevelwiseSemifree_coverReplacement M) (P := 𝟙 _) (Category.id_comp _)
      (coverEven_comp_self M) (by simp) (coverEven_comp_coverDiff M) (by simp) (coverEven_sub M)
      (zero_comp.trans hsd.symm) ((Category.id_comp _).trans hsP.symm) hs
  rw [tensorHom_zero, add_zero] at hs'
  have hD : (d ▷ F + e ⊗ₘ δ) ≫ K ◁ π = K ◁ π ≫ d ▷ M :=
    tensorDifferential_comp_whiskerLeft d e δ π (coverDiff_comp_coverProj M)
  have hπ' : IsTotalEquiv (K ◁ π) (d ▷ F + e ⊗ₘ δ) (d ▷ M) := by
    refine isTotalEquiv_of_surjective (K ◁ π) _ _
      (tensorDifferential_sq hK.d_d hK.e_d (coverDiff_comp_self M))
      (whiskerRight_comp_self hK.d_d M) hD
      (fun n => LinearMap.lTensor_surjective (K.obj n) (surjective_coverProj M n))
      (fun n x hx hdx => ?_)
    obtain ⟨ι, b, rank, hb⟩ := hK.exists_basis n
    have : Module.Free (A.obj n) (K.obj n) := Module.Free.of_basis b
    let κ := kernel.ι π
    let δZ : kernel π ⟶ kernel π :=
      kernel.lift π (κ ≫ δ) (by rw [Category.assoc, hπδ, comp_zero, comp_zero])
    have hκ : δZ ≫ κ = κ ≫ δ := kernel.lift_ι _ _ _
    have hκinj := PresheafOfModules.injective_of_mono κ n
    have hZ : Function.Exact (δZ.app n) (δZ.app n) := fun z => by
      constructor
      · intro hz
        obtain ⟨y, hy, hy'⟩ := exists_kernel_coverProj_boundary M n (κ.app n z)
          (app_congr (kernel.condition π) n z)
          ((app_congr hκ n z).symm.trans ((congrArg (κ.app n) hz).trans (map_zero _)))
        obtain ⟨w, rfl⟩ := (exact_app_kernel π n y).1 hy
        exact ⟨w, hκinj ((app_congr hκ n w).trans hy')⟩
      · rintro ⟨w, rfl⟩
        refine hκinj ((app_congr hκ n _).trans ((congrArg (δ.app n) (app_congr hκ n w)).trans ?_))
        exact (app_congr (coverDiff_comp_self M) n _).trans (map_zero _).symm
    let D : K ⊗ kernel π ⟶ K ⊗ kernel π := d ▷ kernel π + e ⊗ₘ δZ
    have hDκ : D ≫ K ◁ κ = K ◁ κ ≫ (d ▷ F + e ⊗ₘ δ) := by
      change (d ▷ kernel π + e ⊗ₘ δZ) ≫ K ◁ κ = K ◁ κ ≫ (d ▷ F + e ⊗ₘ δ)
      rw [Preadditive.add_comp, Preadditive.comp_add, whisker_exchange, ← id_tensorHom K κ,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hκ, Category.id_comp, Category.comp_id]
    have hDexact : Function.Exact (D.app n) (D.app n) :=
      isKFlat_of_basis (C := K.obj n) (d.app n) (e.app n) b rank
        (congrArg (fun φ => φ.app n) hK.d_d) (congrArg (fun φ => φ.app n) hK.e_d)
        (fun i => (hb i).1) (fun i => (hb i).2) ((kernel π).obj n) (δZ.app n) hZ
    have hinj : Function.Injective ((K ◁ κ).app n) :=
      Module.Flat.lTensor_preserves_injective_linearMap (R := A.obj n) (M := K.obj n)
        (κ.app n).hom hκinj
    obtain ⟨u, rfl⟩ := (lTensor_exact (K.obj n) (exact_app_kernel π n)
      (surjective_coverProj M n) x).1 hx
    obtain ⟨w, hw⟩ := (hDexact u).1
      (hinj ((app_congr hDκ n u).trans (hdx.trans (map_zero _).symm)))
    refine ⟨(K ◁ κ).app n w, ?_, (app_congr hDκ n w).symm.trans (congrArg _ hw)⟩
    exact (lTensor_exact (K.obj n) (exact_app_kernel π n) (surjective_coverProj M n) _).2 ⟨w, rfl⟩
  have hcomp := IsHomologyEquiv.comp
    (totalHom_totalMap _ (K ◁ s) (d ▷ _) (d ▷ F + e ⊗ₘ δ) (by
      rw [Preadditive.comp_add, whisker_exchange, ← id_tensorHom K s, tensorHom_comp_tensorHom,
        hsd, tensorHom_zero, add_zero]))
    (totalHom_totalMap _ (K ◁ π) _ _ hD) hs' hπ'
  rwa [← totalHom_comp, ← MonoidalCategory.whiskerLeft_comp, hsπ] at hcomp

section BaseChange

variable {R : SimplicialObject CommRingCat.{u}}
  (v : A ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat)

/-- The map of rings, as a map of modules over the source. -/
noncomputable def ringUnit :
    𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ ringModule v :=
  (ringModule v).unitHomEquiv.symm (sectionsMk (fun n => (1 : R.obj n))
    fun _ _ θ => map_one (R.map θ).hom)

variable {v} {T : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} {dT : T ⟶ T}
  {g : K ⟶ (PresheafOfModules.restrictScalars v).obj T}

/-- **Base change along an equivalence of simplicial rings keeps total homology.** -/
theorem IsTotalEquiv.of_baseChange (hK : IsLevelwiseSemifree d e)
    (hg : d ≫ g = g ≫ (PresheafOfModules.restrictScalars v).map dT)
    (hb : ∀ n, Function.Bijective ((smulHom v g).app n)) (h : IsTotalEquiv (ringUnit v) 0 0) :
    IsTotalEquiv g d ((PresheafOfModules.restrictScalars v).map dT) := by
  have hD : d ▷ ringModule v ≫ smulHom v g =
      smulHom v g ≫ (PresheafOfModules.restrictScalars v).map dT := by
    have := differential_comp_smulHom v g d e dT hg
    rwa [tensorHom_zero, add_zero] at this
  have h₁ : IsTotalEquiv (K ◁ ringUnit v) (d ▷ _) (d ▷ ringModule v) :=
    IsTotalEquiv.whiskerLeft_unit hK (ringUnit v) h
  have h₂ := h₁.comp (totalHom_totalMap _ _ _ _ (whisker_exchange d (ringUnit v)).symm)
    (totalHom_totalMap _ _ _ _ hD)
    (IsHomologyEquiv.of_bijective (totalHom_totalMap _ _ _ _ hD) (totalHom_bijective _ hb))
  rw [← totalHom_comp] at h₂
  refine h₂.of_square
    (F := totalHom _ (ρ_ K).hom) (F' := AddMonoidHom.id _)
    (totalHom_bijective _ fun n => ConcreteCategory.bijective_of_isIso
      ((PresheafOfModules.evaluation _ n).map (ρ_ K).hom))
    Function.bijective_id (totalHom_totalMap _ _ _ _ (rightUnitor_naturality d)) (fun _ => rfl)
    fun x => ?_
  have e₁ : (ρ_ K).hom ≫ g = K ◁ ringUnit v ≫ smulHom v g := by
    refine tensor_hom_ext fun n y (r : A.obj n) => ?_
    change g.app n (r • y) = (show R.obj n from (show R.obj n from (v.app n).hom r) • (1 : R.obj n))
      • (show T.obj n from g.app n y)
    rw [map_smul, smul_eq_mul, mul_one]
    rfl
  exact (DFunLike.congr_fun (totalHom_comp _ _) x).symm.trans
    (congrArg (fun φ => totalHom _ φ x) e₁)

end BaseChange

end SimplicialDifferential
