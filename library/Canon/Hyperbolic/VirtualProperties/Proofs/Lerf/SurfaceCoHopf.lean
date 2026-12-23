/-
Injective endomorphisms of the groups of closed orientable surfaces other than the torus are onto.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup

/-!
# Surface groups are co-Hopfian

An injective endomorphism of the group of a closed orientable surface has image of finite index.
A normal subgroup of finite index inside the image has, as the abelianised group of a covering,
the rank that its index gives, and it gives the same rank for its index in the image; so the
image is everything when the genus is at least two.  The torus group is excluded by cyclic
centralisers.

## Main results

* `LowDimensionalTopology.surjective_of_injective_orientableWord`: surface groups other than the torus group.
* `LowDimensionalTopology.forall_surjective_of_injective_orientableWord`: surface subgroups of a group with
  cyclic centralisers.
-/

noncomputable section

open Function Canon

namespace LowDimensionalTopology

/-- Free abelian groups with isomorphisms to the same group have the same rank. -/
private theorem rank_eq {A : Type*} [AddCommGroup A] {r s : ℕ} (a : A ≃+ (Fin r → ℤ))
    (b : A ≃+ (Fin s → ℤ)) : r = s := by
  simpa using (a.symm.trans b).toIntLinearEquiv.finrank_eq

/-- An injective endomorphism of the group of a closed surface of genus at least two is onto. -/
private theorem surjective_of_isOfType {T : Type} [TopologicalSpace T] {g : ℕ}
    (hT : Surface.IsOfType T g 0 0) (hg : 2 ≤ g) (x : T)
    [Nontrivial (FundamentalGroup T x)] (f : FundamentalGroup T x →* FundamentalGroup T x)
    (hf : Injective f) (hcl : IsClosedTopologicalManifold 2 T) : Surjective f := by
  have := hT.connectedSpace
  have hA : f.range.FiniteIndex :=
    finiteIndex_range_of_isClosedTopologicalManifold_two hcl hcl f hf
  set N := f.range.normalCore
  set M := N.comap f
  have hNA : N ≤ f.range := Subgroup.normalCore_le _
  have hMk : M.index = N.relIndex f.range := Subgroup.index_comap N f
  have hMfin : M.FiniteIndex := ⟨by
    rw [hMk]
    intro h
    have := Subgroup.relIndex_mul_index hNA
    rw [h, zero_mul] at this
    exact Subgroup.FiniteIndex.index_ne_zero this.symm⟩
  obtain ⟨r, ⟨a⟩, -, hr⟩ := hT.exists_addEquiv_abelianization_ker x (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  obtain ⟨s, ⟨b⟩, -, hs⟩ := hT.exists_addEquiv_abelianization_ker x (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective M)
  let e : (QuotientGroup.mk' M).ker ≃* (QuotientGroup.mk' N).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' M)).trans
      ((M.equivMapOfInjective f hf).trans ((MulEquiv.subgroupCongr
        (Subgroup.map_comap_eq_self hNA)).trans
          (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).symm))
  have hrs : r = s :=
    rank_eq a ((MulEquiv.toAdditive (MulEquiv.abelianizationCongr e.symm)).trans b)
  have hr' := hr rfl
  have hs' := hs rfl
  rw [← Subgroup.index_eq_card] at hr' hs'
  subst hrs
  have hNM : N.index = M.index := by
    zify at hr' hs' ⊢
    have h2 : (2 : ℤ) * g - 2 ≠ 0 := by omega
    exact mul_right_cancel₀ h2 (by linarith)
  have hA1 : f.range.index = 1 := by
    have h := Subgroup.relIndex_mul_index hNA
    rw [← hMk, hNM] at h
    exact (mul_eq_left₀ hMfin.index_ne_zero).1 h
  exact MonoidHom.range_eq_top.1 (Subgroup.index_eq_one.1 hA1)

/-- **Surface groups are co-Hopfian**: an injective endomorphism of the group of a closed
orientable surface other than the torus is onto. -/
theorem surjective_of_injective_orientableWord {U : Type*} [Group U] {g : ℕ}
    (e : U ≃* PresentedGroup {SurfaceWord.orientableWord g}) (hg : g ≠ 1) (f : U →* U)
    (hf : Injective f) : Surjective f := by
  rcases g.eq_zero_or_pos with rfl | hg0
  · have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) :=
      subsingleton_of_forall_eq 1 fun w =>
        Subgroup.mem_bot.1 (PresentedGroup.generated_by _ ⊥ (fun i => isEmptyElim i) w)
    exact fun u => ⟨u, e.injective (Subsingleton.elim _ _)⟩
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hT.compactSpace
  have := hT.t2Space
  have := hT.connectedSpace
  let x : Surface.standard g := Classical.arbitrary _
  have hcl : IsClosedTopologicalManifold 2 (Surface.standard g) :=
    ⟨inferInstance, inferInstance, inferInstance,
      Set.eq_univ_of_forall (Surface.StandardModel.exists_chart g)⟩
  obtain ⟨c⟩ := hT.nonempty_mulEquiv_surfaceGroup x
  let d : FundamentalGroup (Surface.standard g) x ≃* U := c.trans e.symm
  have : Nontrivial (FundamentalGroup (Surface.standard g) x) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨r, ⟨a⟩, -, hr⟩ := hT.exists_addEquiv_abelianization_ker x
      (1 : FundamentalGroup (Surface.standard g) x →* Multiplicative (ZMod 1))
      (fun y => ⟨1, Subsingleton.elim _ _⟩)
    have hr' := hr rfl
    simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hr'
    have : Subsingleton (Fin r → ℤ) :=
      (a.surjective.comp (Additive.ofMul.surjective.comp QuotientGroup.mk_surjective)).subsingleton
    exact absurd (Subsingleton.elim (fun _ : Fin r => (0 : ℤ)) fun _ => 1)
      fun h => zero_ne_one (congrFun h ⟨0, by omega⟩)
  have h := surjective_of_isOfType hT (by omega) x
    ((d.symm.toMonoidHom.comp f).comp d.toMonoidHom)
    (d.symm.injective.comp (hf.comp d.injective)) hcl
  intro u
  obtain ⟨v, hv⟩ := h (d.symm u)
  exact ⟨d v, d.symm.injective hv⟩

/-- **Surface subgroups of a group with cyclic centralisers are co-Hopfian**, none of them being
a torus group. -/
theorem forall_surjective_of_injective_orientableWord {G : Type*} [Group G]
    (hcyc : ∀ a : G, a ≠ 1 → ∃ p, ∀ h, Commute a h → h ∈ Subgroup.zpowers p) :
    ∀ (g : ℕ) (U : Subgroup G), Nonempty (U ≃* PresentedGroup {SurfaceWord.orientableWord g}) →
      ∀ f : U →* U, Injective f → Surjective f := by
  rintro g U ⟨e⟩ f hf
  refine surjective_of_injective_orientableWord e (fun hg => ?_) f hf
  subst hg
  obtain ⟨e₁⟩ := CharacterVariety.nonempty_mulEquiv_orientableWord_one
  let d : U ≃* Multiplicative (ℤ × ℤ) := e.trans e₁
  let a := d.symm (.ofAdd (1, 0))
  let b := d.symm (.ofAdd (0, 1))
  have ha : (a : G) ≠ 1 := fun h => by
    have := congrArg d (Subtype.ext h : a = 1)
    simp [a, Prod.ext_iff] at this
  obtain ⟨p, hp⟩ := hcyc a ha
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hp a (Commute.refl _))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
    (hp b (congrArg Subtype.val (d.injective (by simp [mul_comm]) : a * b = b * a)))
  have hab : a ^ j = b ^ i := Subtype.ext (by
    rw [SubgroupClass.coe_zpow, SubgroupClass.coe_zpow, ← hi, ← hj, ← zpow_mul, ← zpow_mul,
      mul_comm])
  have := congrArg d hab
  simp [a, b, Prod.ext_iff, ← ofAdd_zsmul] at this
  exact ha (by rw [← hi, this.2.symm, zpow_zero])

end LowDimensionalTopology
