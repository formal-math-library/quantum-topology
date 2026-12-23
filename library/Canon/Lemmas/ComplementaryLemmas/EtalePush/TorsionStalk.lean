import Canon.Lemmas.ComplementaryLemmas.EtalePush.TorsionExtend

/-!
# Stalks of symmetric powers of the characters of the torsion

Let `E_N` be the kernel of multiplication by `N`, and finite étale. The stalk of the presheaf
`ℤ/N ⊗ Sym^k Hom(E_N, ℚ/ℤ)` at a geometric point is its value there
(`ComplementaryLemmas.TorsionStalk.bijective_value`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.TorsionStalk

/-- An element of `ℤ/N ⊗ Sym^k M` involves only finitely many elements of `M`. -/
lemma exists_finset_symModMap_eq {M : Type u} [AddCommGroup M] (k : ℕ) {N N' : ℕ}
    (h : N ∣ N') (s : ZMod N' ⊗[ℤ] Sym[ℤ]^k M) :
    ∃ T : Finset M, ∀ {M' : Type u} [AddCommGroup M'] (f g : M →+ M'), (∀ m ∈ T, f m = g m) →
      symModMap k h f s = symModMap k h g s := by
  classical
  induction s with
  | zero => exact ⟨∅, fun f g _ ↦ by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    refine ⟨T ∪ T', fun f g hfg ↦ ?_⟩
    rw [map_add, map_add, hT f g fun m hm ↦ hfg m (Finset.mem_union_left _ hm),
      hT' f g fun m hm ↦ hfg m (Finset.mem_union_right _ hm)]
  | tmul c x =>
    suffices H : ∃ T : Finset M, ∀ {M' : Type u} [AddCommGroup M'] (f g : M →+ M'),
        (∀ m ∈ T, f m = g m) → symPowMap k f x = symPowMap k g x by
      obtain ⟨T, hT⟩ := H
      exact ⟨T, fun f g hfg ↦ by rw [symModMap_tmul, symModMap_tmul, hT f g hfg]⟩
    induction x using AddCon.induction_on with | _ t
    change ∃ T : Finset M, ∀ {M' : Type u} [AddCommGroup M'] (f g : M →+ M'),
      (∀ m ∈ T, f m = g m) → symPowMap k f (SymmetricPower.mk ℤ (Fin k) M t) =
        symPowMap k g (SymmetricPower.mk ℤ (Fin k) M t)
    simp only [symPowMap_mk]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      refine ⟨Finset.univ.image m, fun f g hfg ↦ ?_⟩
      simp only [map_smul, PiTensorProduct.map_tprod]
      have h1 : (fun i ↦ f.toIntLinearMap (m i)) = fun i ↦ g.toIntLinearMap (m i) :=
        funext fun i ↦ hfg _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
      rw [h1]
    | add x y hx hy =>
      obtain ⟨T, hT⟩ := hx
      obtain ⟨T', hT'⟩ := hy
      refine ⟨T ∪ T', fun f g hfg ↦ ?_⟩
      rw [map_add, map_add, map_add, map_add,
        hT f g fun m hm ↦ hfg m (Finset.mem_union_left _ hm),
        hT' f g fun m hm ↦ hfg m (Finset.mem_union_right _ hm)]

variable {S : Scheme.{u}} (E : CommGrp (Over S)) (N k : ℕ) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ S)

/-- The restriction of the sections of `ℤ/N ⊗ Sym^k Hom(E_N, ℚ/ℤ)` to a geometric point. -/
def value : (pointSmallEtale x).presheafFiber.obj (torsionSym E N k) ⟶
    AddCommGrpCat.of (ZMod N ⊗[ℤ] Sym[ℤ]^k (torsionDual E N (Over.mk x))) :=
  (pointSmallEtale x).presheafFiberDesc
    (fun V v ↦ AddCommGrpCat.ofHom (symModMap k dvd_rfl (torsionDual.map E N v)))
    fun V W f v ↦ by
      refine (AddCommGrpCat.ofHom_comp _ _).symm.trans (congrArg AddCommGrpCat.ofHom ?_)
      rw [← symModMap_comp]
      exact congrArg (symModMap k dvd_rfl)
        (torsionDual.map_comp E N v ((Etale.forget S).map f)).symm

lemma value_toPresheafFiber {V : S.Etale} (v : (pointSmallEtale x).fiber.obj V)
    (s : (torsionSym E N k).obj (op V)) :
    value E N k x ((pointSmallEtale x).toPresheafFiber V v (torsionSym E N k) s) =
      symModMap k dvd_rfl (torsionDual.map E N v) s :=
  ConcreteCategory.congr_hom
    ((pointSmallEtale x).toPresheafFiber_presheafFiberDesc _ _ V v) s

/-- Let `E_N` be finite étale. The stalk of `ℤ/N ⊗ Sym^k Hom(E_N, ℚ/ℤ)` at a geometric point is its
value there. -/
theorem bijective_value [IsFinite (torsionScheme E N).hom]
    [AlgebraicGeometry.Etale (torsionScheme E N).hom] :
    Function.Bijective (value E N k x) := by
  obtain ⟨V₀, v₀, g, hg⟩ := exists_extend x E N
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨V, v, s, rfl⟩ := (pointSmallEtale x).toPresheafFiber_jointly_surjective r
    rw [value_toPresheafFiber] at hr
    obtain ⟨T, hT⟩ := exists_finset_symModMap_eq k (dvd_refl N) s
    obtain ⟨V₁, v₁, a, b, ha, hb⟩ : ∃ (V₁ : S.Etale) (v₁ : (pointSmallEtale x).fiber.obj V₁)
        (a : V₁ ⟶ V) (b : V₁ ⟶ V₀), (pointSmallEtale x).fiber.map a v₁ = v ∧
          (pointSmallEtale x).fiber.map b v₁ = v₀ := by
      obtain ⟨P, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs (C := (pointSmallEtale x).fiber.Elements)
        ⟨V, v⟩ ⟨V₀, v₀⟩
      exact ⟨P.1, P.2, a.1, b.1, a.2, b.2⟩
    let a₁ := torsionDual.map E N ((Etale.forget S).map a)
    let b₁ := ((torsionDual.map E N ((Etale.forget S).map b)).comp g).comp (torsionDual.map E N v)
    have ha₁ : (torsionDual.map E N v₁).comp a₁ = torsionDual.map E N v :=
      (torsionDual.map_comp E N v₁ _).symm.trans (congrArg (torsionDual.map E N) ha)
    have hb₁ : (torsionDual.map E N v₁).comp b₁ = torsionDual.map E N v := by
      have h := (torsionDual.map_comp E N v₁ _).symm.trans (congrArg (torsionDual.map E N) hb)
      rw [← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc, h, hg, AddMonoidHom.id_comp]
    let R (m : T) : Sieve V₁ :=
      { arrows V₂ f := torsionDual.map E N ((Etale.forget S).map f) (a₁ m - b₁ m) = 0
        downward_closed := by
          intro V₂ V₃ f hf e
          rw [Functor.map_comp, torsionDual.map_comp, AddMonoidHom.comp_apply, hf, map_zero] }
    obtain ⟨V₂, f, v₂, hv₂, hf⟩ := exists_forall_mem (pointSmallEtale x) (v := v₁) (R := R)
      fun m ↦ exists_map_eq_zero v₁ (by
        rw [map_sub, sub_eq_zero]
        exact (DFunLike.congr_fun ha₁ m.1).trans (DFunLike.congr_fun hb₁ m.1).symm)
    refine (((pointSmallEtale x).toPresheafFiber_eq_iff' V v s 0).2
      ⟨V₂, f ≫ a, v₂, ?_, ?_⟩).trans (map_zero _)
    · rw [Functor.map_comp_apply, hv₂, ha]
    · refine Eq.trans ?_ (map_zero ((torsionSym E N k).map (f ≫ a).op).hom).symm
      have h1 : torsionDual.map E N ((Etale.forget S).map (f ≫ a)) =
          (torsionDual.map E N ((Etale.forget S).map f)).comp a₁ := by
        rw [Functor.map_comp, torsionDual.map_comp]
      refine (congrArg (fun f ↦ symModMap k dvd_rfl f s) h1).trans ((hT _
        ((torsionDual.map E N ((Etale.forget S).map f)).comp b₁) fun m hm ↦ ?_).trans ?_)
      · exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hf ⟨m, hm⟩))
      · rw [← AddMonoidHom.comp_assoc, symModMap_comp k dvd_rfl dvd_rfl]
        exact (congrArg _ hr).trans (map_zero _)
  · refine ⟨(pointSmallEtale x).toPresheafFiber V₀ v₀ (torsionSym E N k)
      (symModMap k dvd_rfl g d), ?_⟩
    refine (value_toPresheafFiber E N k x _ _).trans ?_
    rw [← AddMonoidHom.comp_apply, ← symModMap_comp]
    refine (congrArg (fun f ↦ symModMap k dvd_rfl f d) hg).trans ?_
    rw [symModMap_id]
    rfl

end ComplementaryLemmas.TorsionStalk
