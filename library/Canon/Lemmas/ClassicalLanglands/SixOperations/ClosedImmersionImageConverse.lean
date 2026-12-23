import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionImage
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts

/-!
# A module with quasi-coherent direct image is quasi-coherent

In a chart on which a bimodule `T` has a frame from the right, on one member of which the functions
of the target move to the right, a module `L` is a direct summand of `g_* (T ⊗ L)` by `l ↦ e₀ ⊗ l`.
So it is localizing when the direct image is: along an immersion of smooth schemes a D-module with
quasi-coherent direct image is quasi-coherent off the boundary.

## Main results

* `ClassicalLanglands.RelativeBimodule.isLocalizingOn_of_pushforward_sheafTensor`
* `ClassicalLanglands.isQuasicoherentDModule_of_pushforwardModules`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Z W : Scheme.{u}} (g : Z ⟶ W)
  {S R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (θ : W.ringCatSheaf ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z)).obj S)
  {T : RelativeBimodule (𝟙 Z.toTopCat) S.obj R.obj} (c : Z.ringCatSheaf ⟶ R)
  (L : SheafOfModules.{u} R) {W' : W.Opens} (hW : IsCompact (g ⁻¹ᵁ W' : Set Z))
  (hπ : Function.Surjective (g.app W')) {ι : Type u}
  {e : ι → T.carrier.obj (op (g ⁻¹ᵁ W'))} (he : T.IsFreeBelow e) (a₀ : ι)
  (hfun : ∀ b : Γ(W, W'), leftScalar g θ b • e a₀ =
    T.act (selfNhds (g ⁻¹ᵁ W')).2 (MulOpposite.op (rightScalar c (g.app W' b))) (e a₀))

include hfun in
/-- Powers of a function move to the right on restrictions of the distinguished member of the
frame. -/
lemma leftScalar_pow_smul_scatter_single {W'' : W.Opens} (h : W'' ≤ W') (b : Γ(W, W')) (n : ℕ)
    (m : L.val.obj (op (g ⁻¹ᵁ W''))) :
    leftScalar g θ (W.presheaf.map (homOfLE h).op b) ^ n •
        T.scatter e L.val (homOfLE (g.preimage_mono h)) (Finsupp.single a₀ m) =
      T.scatter e L.val (homOfLE (g.preimage_mono h)) (Finsupp.single a₀
        (rightScalar c (Z.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app W' b ^ n)) • m)) := by
  have he₀ : leftScalar g θ b ^ n • e a₀ =
      T.act (selfNhds (g ⁻¹ᵁ W')).2 (MulOpposite.op (rightScalar c (g.app W' b ^ n))) (e a₀) := by
    rw [← map_pow, hfun, map_pow]
  rw [scatter_single, scatter_single, smul_tmul, ← map_leftScalar g θ h b, ← map_pow, ← res_smul,
    he₀, res_act, ← map_rightScalar c (g.preimage_mono h) (g.app W' b ^ n),
    ← T.act_map_right (homOfLE (g.preimage_mono h)) (selfNhds _).2]
  exact T.act_tmul (selfNhds _) _ _ m

include hW hπ he hfun in
/-- **A module is localizing where its direct image is.** -/
theorem isLocalizingOn_of_pushforward_sheafTensor
    (hM : Scheme.Modules.IsLocalizingOn
      ((SheafOfModules.pushforward.{u} θ).obj (T.sheafTensorOnSheaves.obj L)) W') :
    Scheme.Modules.IsLocalizingOn ((toModules c).obj L) (g ⁻¹ᵁ W') := by
  classical
  refine ⟨fun f (m : L.val.obj (op (Z.basicOpen f))) => ?_,
    fun f (m : L.val.obj (op (g ⁻¹ᵁ W'))) hm => ?_⟩
  all_goals
    obtain ⟨b, rfl⟩ := hπ f
    let i : g ⁻¹ᵁ W.basicOpen b ⟶ g ⁻¹ᵁ W' := homOfLE (g.preimage_mono (W.basicOpen_le b))
  · let m' : L.val.obj (op (g ⁻¹ᵁ W.basicOpen b)) :=
      L.val.map (eqToHom (Scheme.preimage_basicOpen g b)).op m
    obtain ⟨n, t, ht⟩ := hM.exists_lift b
      (T.tensorSection L _ (T.scatter e L.val i (Finsupp.single a₀ m')))
    obtain ⟨x, rfl⟩ := (he.bijective_tensorSection L hW (𝟙 _)).2 t
    obtain ⟨d, rfl⟩ := (he.bijective_scatter L.val (𝟙 _)).2 x
    refine ⟨n, d a₀, ?_⟩
    have h1 : T.restrict i (T.scatter e L.val (𝟙 _) d) = T.scatter e L.val i
        (Finsupp.single a₀ (rightScalar c (Z.presheaf.map i.op (g.app W' b ^ n)) • m')) := by
      rw [← leftScalar_pow_smul_scatter_single g θ c L a₀ hfun (W.basicOpen_le b) b n m']
      refine he.injective_tensorSection L i ?_
      refine ((T.map_tensorSection L i _).symm.trans ht).trans ?_
      rw [map_smul]
      exact congrArg (fun r : S.obj.obj (op (g ⁻¹ᵁ W.basicOpen b)) =>
          r • T.tensorSection L _ (T.scatter e L.val i (Finsupp.single a₀ m')))
        (map_pow (leftScalar g θ) _ n)
    rw [restrict_scatter] at h1
    have h2 := DFunLike.congr_fun ((he.bijective_scatter L.val _).1 h1) a₀
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.single_eq_same] at h2
    let j : Z.basicOpen (g.app W' b) ⟶ g ⁻¹ᵁ W.basicOpen b :=
      eqToHom (Scheme.preimage_basicOpen g b).symm
    have h3 := congrArg (L.val.map j.op) h2
    have hm : L.val.map j.op m' = m :=
      (ConcreteCategory.congr_hom (L.val.presheaf.map_comp
        (eqToHom (Scheme.preimage_basicOpen g b)).op j.op) m).symm.trans
        (ConcreteCategory.congr_hom (L.val.presheaf.map_id _) m)
    refine ((ConcreteCategory.congr_hom (L.val.presheaf.map_comp i.op j.op) (d a₀)).trans
      h3).trans ?_
    refine ((L.val.map_smul j.op _ m').trans (congrArg (_ • ·) hm)).trans ?_
    refine congrArg (fun r => r • m) ((map_rightScalar c j.le _).trans
      (congrArg (rightScalar c) ?_))
    exact (ConcreteCategory.congr_hom (Z.presheaf.map_comp i.op j.op) (g.app W' b ^ n)).symm.trans
      (map_pow _ _ n)
  · have h1 : T.restrict i (T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m)) = 0 := by
      have hres : L.val.map i.op m = 0 := by
        have h := congrArg (L.val.map (eqToHom (Scheme.preimage_basicOpen g b)).op) hm
        exact (ConcreteCategory.congr_hom (L.val.presheaf.map_comp
          (homOfLE (Z.basicOpen_le (g.app W' b))).op
          (eqToHom (Scheme.preimage_basicOpen g b)).op) m).trans (h.trans (map_zero _))
      rw [restrict_scatter, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        show restrictHom L.val i m = 0 from hres, Finsupp.single_zero, map_zero]
    obtain ⟨n, hn⟩ := hM.exists_torsion b
      (T.tensorSection L _ (T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m)))
      ((T.map_tensorSection L i _).trans ((congrArg _ h1).trans (map_zero _)))
    refine ⟨n, ?_⟩
    have he₀ : leftScalar g θ (b ^ n) • e a₀ = T.act (selfNhds (g ⁻¹ᵁ W')).2
        (MulOpposite.op (rightScalar c (g.app W' b ^ n))) (e a₀) := by
      rw [hfun, map_pow]
    have h2 : T.scatter e L.val (𝟙 _) (Finsupp.single a₀ (rightScalar c (g.app W' b ^ n) • m)) =
        leftScalar g θ (b ^ n) • T.scatter e L.val (𝟙 _) (Finsupp.single a₀ m) := by
      rw [scatter_single, scatter_single, res_id, smul_tmul, he₀]
      exact (T.act_tmul (selfNhds _) _ (e a₀) m).symm
    have h3 : T.tensorSection L _ (T.scatter e L.val (𝟙 _)
        (Finsupp.single a₀ (rightScalar c (g.app W' b ^ n) • m))) = 0 := by
      rw [h2, map_smul]
      exact hn
    have h4 := (he.bijective_scatter L.val (𝟙 _)).1
      ((he.injective_tensorSection L (𝟙 _) (h3.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact Finsupp.single_eq_zero.1 h4


end ClassicalLanglands.RelativeBimodule

namespace ClassicalLanglands

open DerivedGeometry RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] (j : Z ⟶ X) [IsImmersion j.left]
  (L : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- **A D-module whose direct image along a closed immersion is quasi-coherent is
quasi-coherent.** -/
theorem isQuasicoherentDModule_of_pushforwardModules (hclosed : ⊤ ≤ j.left.coborderRange)
    (hM : isQuasicoherentDModule X
      ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L))) :
    isQuasicoherentDModule Z L := by
  have key : ∀ z : Z.left, ∃ V : Z.left.Opens, z ∈ V ∧ IsAffineOpen V ∧
      Scheme.Modules.IsLocalizingOn ((forgetAction Z).obj L) V := fun z => by
    obtain ⟨U, hU, hzU, hUle, hbot | ⟨hV, hπ, r, d, c, hker⟩⟩ :=
      exists_adapted_affineOpen j hclosed (x := j.left z) trivial
    · exact absurd (show z ∈ j.left ⁻¹ᵁ U from hzU) (hbot ▸ id)
    obtain ⟨-, ι, e, a₀, he, -, hfun, -⟩ :=
      exists_isFreeBelow_transferBimoduleLeft j hU (hUle.trans hclosed) c hker
    have : ((SheafOfModules.pushforward.{u} (immersionScalars j)).obj
        ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)).IsQuasicoherent := hM
    refine ⟨_, hzU, hV, isLocalizingOn_of_pushforward_sheafTensor j.left (immersionScalars j)
      (structureToDifferentialOperatorSheaf Z) L hV.isCompact ?_ he a₀ ?_
      (Scheme.Modules.isLocalizingOn_of_isAffineOpen hU)⟩
    · exact fun x => (hπ x).imp fun a ha => (preimageSections_apply j U a).symm.trans ha
    · exact fun b => (hfun b).trans (congrArg (fun y => rightAction j (transferBimoduleLeft j)
        (mulOn Z (j.left ⁻¹ᵁ U) y) (e a₀)) (preimageSections_apply j U b))
  choose V hzV hV hloc using key
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ V hV
    (eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z, hzV z⟩) hloc

end ClassicalLanglands

end
