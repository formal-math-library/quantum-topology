import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Counit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraCounit

/-!
# Modules supported on a closed subspace are direct images

Functions vanishing on the support of a quasi-coherent D-module act locally nilpotently on its
germs. So when a bimodule `T` on a closed subspace is presented by pullbacks of such functions in
the situation of Kashiwara's equivalence, the module is `f_* (T ⊗ N)` for some `N`.

## Main results

* `ClassicalLanglands.exists_iterate_stalkSMul_mulOn_eq_zero`
* `ClassicalLanglands.RelativeBimodule.essImage_embeddingImage_of_presented`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

open SixOperations SheafRightQuotient

section Nilpotent

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule Y M)
  {V : Y.left.Opens} {d : ℕ} (h : Fin d → Γ(Y.left, V)) {y : Y.left} (hy : y ∈ V)

include hM in
/-- Functions without points in the support of a quasi-coherent D-module act locally nilpotently
on its germs. -/
theorem exists_iterate_stalkSMul_mulOn_eq_zero
    (hsupp : ∀ l, ∀ z ∈ Y.left.basicOpen (h l),
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) z).obj M))
    (t : (SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M) (l : Fin d) :
    ∃ p : ℕ, (stalkSMul (differentialOperatorSheaf Y) (fun l => mulOn Y V (h l)) hy M l)^[p] t
      = 0 := by
  let R := differentialOperatorSheaf Y
  let a : Fin d → R.obj.obj (op V) := fun l => mulOn Y V (h l)
  obtain ⟨W, hW, hyW, s, rfl⟩ := exists_germ_le R hy M t
  obtain ⟨V', hV', hyV', hle⟩ :=
    Opens.isBasis_iff_nbhd.1 Y.left.isBasis_affineOpens hyW
  let h' : Γ(Y.left, V') := restrictSections Y (hle.trans hW) (h l)
  let s' : sectionsModule Y M V' := M.val.presheaf.map (homOfLE hle).op s
  have hs : SheafOfModules.stalkGerm M W y hyW s = SheafOfModules.stalkGerm M V' y hyV' s' :=
    (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hle) y hyV' s).symm
  have hiter : ∀ p, (stalkSMul R a hy M l)^[p] (SheafOfModules.stalkGerm M V' y hyV' s') =
      SheafOfModules.stalkGerm M V' y hyV' (mulOn Y V' (h' ^ p) • s') := fun p => by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Function.iterate_succ_apply', ih]
      refine (stalkSMul_germ R a hy M l (hle.trans hW) hyV' _).trans (congrArg _ ?_)
      rw [pow_succ', map_mul]
      refine (congrArg (· • (mulOn Y V' (h' ^ p) • s')) ?_).trans (mul_smul _ _ _).symm
      exact restrictOperators_mulOn (hle.trans hW) (h l)
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have hres : M.val.presheaf.map (homOfLE (Y.left.basicOpen_le h')).op s' = 0 := by
    refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ _ _ _ fun z hz => ?_
    have hz' : z ∈ Y.left.basicOpen (h l) :=
      ((Y.left.basicOpen_res (h l) (homOfLE (hle.trans hW)).op).le hz).2
    have := AddCommGrpCat.subsingleton_of_isZero (hsupp l z hz')
    exact Subsingleton.elim (α := (SheafOfModules.stalkAb R z).obj M) _ _
  obtain ⟨p, hp⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (forgetAction Y).obj M) hV').exists_torsion h' s' hres
  refine ⟨p, ?_⟩
  rw [hs]
  refine (hiter p).trans ((congrArg _ hp).trans (map_zero _))

end Nilpotent

namespace RelativeBimodule

open DerivedTensor (ringStalk)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)
  (hf : Topology.IsClosedEmbedding f)
  (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))

include hf hT in
/-- **A module without stalks off the image is a direct image** when near every point `T` is
presented by pullbacks of sections with dual derivations, locally nilpotent on its germs and on
those of the module, with common kernel free of rank one. -/
theorem essImage_embeddingImage_of_presented {M : SheafOfModules.{u} R}
    (hM : ∀ y, y ∉ Set.range f → IsZero ((SheafOfModules.stalkAb R y).obj M))
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U)) (V : Opens Y)
      (hUV : U ≤ (Opens.map f).obj V) (d : ℕ) (b : Fin d → R.obj.obj (op V))
      (D : Fin d → (inverseImageRing f R.obj).obj.obj (op U))
      (_ : ℚ →+* (inverseImageRing f R.obj).obj.obj (op U)),
      IsPresentedBy T e (pullSections hUV b) ∧ (∀ i j, Commute (b i) (b j)) ∧
      (∀ i j, Commute (D i) (D j)) ∧
      (∀ i j, D i * pullSections hUV b j - pullSections hUV b j * D i =
        if i = j then 1 else 0) ∧
      (∀ (t : T.RightStalk x) l, ∃ p : ℕ, T.leftSMul hx (pullSections hUV b l ^ p) t = 0) ∧
      (∀ t, (∀ l, T.leftSMul hx (pullSections hUV b l) t = 0) →
        ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
          MulOpposite.op c • T.rightGerm U x hx e = t) ∧
      (∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
        MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0) ∧
      ∀ (t : (SheafOfModules.stalkAb R (f x)).obj M) l, ∃ p : ℕ,
        (stalkSMul R b (apply_mem hUV hx) M l)^[p] t = 0) :
    T.embeddingImage.essImage M := by
  have : IsIso (T.sheafTensorAdjunction.counit.app ((inverseImageModules f R).obj M)) := by
    refine isIso_sheafTensorAdjunction_counit T _ fun x => ?_
    obtain ⟨U, hx, e, V, hUV, d, b, D, ι, hpres, hc, hD, hDa, htor, hsp, hfree, hN⟩ := h x
    refine ⟨U, hx, e, d, pullSections hUV b, D, ι, hpres,
      fun i j => (hc i j).map (toGerms hUV), hD, hDa, htor, hsp, hfree, fun t l => ?_⟩
    obtain ⟨t, rfl⟩ := (bijective_restrictGerm (f := f) M x).2 t
    obtain ⟨p, hp⟩ := hN t l
    refine ⟨p, ?_⟩
    have hiter : ∀ q, (stalkSMul _ (pullSections hUV b) hx (inverseImageModule f M) l)^[q]
        (restrictGerm M x t) = restrictGerm M x ((stalkSMul R b (apply_mem hUV hx) M l)^[q] t) :=
      fun q => by
        induction q with
        | zero => rfl
        | succ q ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            stalkSMul_pullSections hUV b hx M l]
    exact (hiter p).trans ((congrArg _ hp).trans (map_zero _))
  exact T.essImage_embeddingImage hf hT hM

end RelativeBimodule

end ClassicalLanglands

end
