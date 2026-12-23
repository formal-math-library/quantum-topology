import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiRigid

/-!
# Covariant derivatives along a derivation of the structure sheaf

Let `D` be a derivation of the structure sheaf, given on the sections over each open, and `M` an
invertible module. A derivative of `M` along `D` is determined by its values on generators, and
prescribed values `w e` on generators `e` come from one if they obey the rule for a change of
generator. Two derivatives differ by a function, and so does the commutator of derivatives along
commuting derivations.

## Main results

* `IsDerivativeAlong.eq_of_generators`, `exists_isDerivativeAlong`: values on generators.
* `IsDerivativeAlong.exists_sub_eq`, `IsDerivativeAlong.exists_comm_eq`: differences and
  commutators.
-/

noncomputable section

universe w u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M : X.Modules}

/-- A derivation of the structure sheaf, on the sections over each open. -/
structure IsSheafDerivation (D : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)),
    X.presheaf.map (homOfLE h).op (D W r) = D W' (X.presheaf.map (homOfLE h).op r)
  /-- It obeys the Leibniz rule. -/
  leibniz : ∀ (W : X.Opens) (r r' : Γ(X, W)), D W (r * r') = r * D W r' + r' * D W r

/-- A derivative of the sections of a module along a derivation of the structure sheaf. -/
structure IsDerivativeAlong (D : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)) (M : X.Modules)
    (a : ∀ W : X.Opens, Γ(M, W) →+ Γ(M, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M, W)), M.res h (a W s) = a W' (M.res h s)
  /-- It obeys the Leibniz rule. -/
  smul : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M, W)), a W (r • s) = D W r • s + r • a W s

variable {D D' : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)} {a b : ∀ W : X.Opens, Γ(M, W) →+ Γ(M, W)}

/-- Sections agreeing on the members of an open cover are equal. -/
theorem eq_of_res_inf_eq {ι : Type w} [Small.{u} ι] {U : ι → X.Opens}
    (hU : ∀ x : X, ∃ i, x ∈ U i) {W : X.Opens} {s t : Γ(M, W)}
    (h : ∀ i, M.res (inf_le_left : W ⊓ U i ≤ W) s = M.res inf_le_left t) : s = t :=
  eq_of_forall_res_eq (fun i => W ⊓ U i) (fun _ => inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ((hU x).imp fun _ hi => ⟨hx, hi⟩)) h

/-- Derivatives with the same values on generators of a cover are equal. -/
theorem IsDerivativeAlong.eq_of_generators (ha : IsDerivativeAlong D M a)
    (hb : IsDerivativeAlong D M b) {ι : Type w} [Small.{u} ι] {U : ι → X.Opens}
    (hU : ∀ x : X, ∃ i, x ∈ U i) (e : ∀ i, Γ(M, U i)) (he : ∀ i, IsGenerator M (e i))
    (h : ∀ i, a (U i) (e i) = b (U i) (e i)) : a = b := by
  funext W
  refine AddMonoidHom.ext fun s => eq_of_res_inf_eq hU fun i => ?_
  obtain ⟨c, hc⟩ := (he i _ (inf_le_right : W ⊓ U i ≤ U i)).2 (M.res inf_le_left s)
  rw [ha.res, hb.res, ← hc, ha.smul, hb.smul, ← ha.res, ← hb.res, h i]

/-- Values on the generators of a cover obeying the rule for a change of generator come from a
derivative. -/
theorem exists_isDerivativeAlong (hD : IsSheafDerivation D) {ι : Type w} [Small.{u} ι]
    (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i) (e : ∀ i, Γ(M, U i))
    (he : ∀ i, IsGenerator M (e i)) (c : ∀ i, Γ(X, U i))
    (hc : ∀ (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (r : Γ(X, W)),
      M.res hj (e j) = r • M.res hi (e i) → X.presheaf.map (homOfLE hj).op (c j) * r =
        D W r + r * X.presheaf.map (homOfLE hi).op (c i)) :
    ∃ a, IsDerivativeAlong D M a ∧ ∀ i, a (U i) (e i) = c i • e i := by
  -- the coefficient with respect to a generator, and the derivative there
  let coord : ∀ (i) (W : X.Opens), W ≤ U i → Γ(M, W) → Γ(X, W) := fun i W h s =>
    (Equiv.ofBijective _ (he i W h)).symm s
  have hcoord : ∀ i W h s, coord i W h s • M.res h (e i) = s := fun i W h s =>
    (Equiv.ofBijective _ (he i W h)).apply_symm_apply s
  have hcoord' : ∀ i W h r, coord i W h (r • M.res h (e i)) = r := fun i W h r =>
    (Equiv.ofBijective _ (he i W h)).symm_apply_apply r
  let loc : ∀ (i) (W : X.Opens), W ≤ U i → Γ(M, W) → Γ(M, W) := fun i W h s =>
    (D W (coord i W h s) + coord i W h s * X.presheaf.map (homOfLE h).op (c i)) • M.res h (e i)
  have hloc : ∀ i W h r, loc i W h (r • M.res h (e i)) =
      (D W r + r * X.presheaf.map (homOfLE h).op (c i)) • M.res h (e i) := fun i W h r => by
    simp only [loc, hcoord']
  have hmap : ∀ {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (x : Γ(X, W)),
      X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op x) =
        X.presheaf.map (homOfLE (h'.trans h)).op x := fun h h' x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hloc_res : ∀ i W W' (h : W ≤ U i) (h' : W' ≤ W) s,
      M.res h' (loc i W h s) = loc i W' (h'.trans h) (M.res h' s) := fun i W W' h h' s => by
    conv_rhs => rw [← hcoord i W h s, res_smul, res_res, hloc]
    rw [res_smul, res_res, map_add, map_mul, hD.res, hmap]
  have hloc_eq : ∀ i j W (hi : W ≤ U i) (hj : W ≤ U j) s, loc i W hi s = loc j W hj s := by
    intro i j W hi hj s
    obtain ⟨r, hr⟩ := (he i W hi).2 (M.res hj (e j))
    have h := hc i j W hi hj r hr.symm
    obtain ⟨t, rfl⟩ := (he j W hj).2 s
    dsimp only
    rw [hloc]
    simp only [← hr, smul_smul]
    rw [hloc, hD.leibniz]
    congr 1
    linear_combination -t * h
  have hex : ∀ (W : X.Opens) (s : Γ(M, W)), ∃ t : Γ(M, W), ∀ i,
      M.res (inf_le_left : W ⊓ U i ≤ W) t = loc i _ inf_le_right (M.res inf_le_left s) := by
    intro W s
    refine (TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ (fun i => W ⊓ U i) W
      (fun i => homOfLE inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ((hU x).imp fun _ hi => ⟨hx, hi⟩))
      (fun i => loc i _ inf_le_right (M.res inf_le_left s)) fun i j => ?_).exists
    change M.res inf_le_left (loc i _ _ _) = M.res inf_le_right (loc j _ _ _)
    rw [hloc_res, hloc_res, res_res, res_res]
    exact hloc_eq _ _ _ _ _ _
  choose F hF using hex
  have hFadd : ∀ W s t, F W (s + t) = F W s + F W t := fun W s t =>
    eq_of_res_inf_eq hU fun i => by
      obtain ⟨p, hp⟩ := (he i _ (inf_le_right : W ⊓ U i ≤ U i)).2 (M.res inf_le_left s)
      obtain ⟨q, hq⟩ := (he i _ (inf_le_right : W ⊓ U i ≤ U i)).2 (M.res inf_le_left t)
      rw [hF, res_add, res_add, hF, hF, ← hp, ← hq, ← add_smul, hloc, hloc, hloc, map_add,
        ← add_smul]
      congr 1
      ring
  refine ⟨fun W => AddMonoidHom.mk' (F W) (hFadd W), ⟨fun {W W'} h s => ?_, fun W r s => ?_⟩,
    fun i => eq_of_res_inf_eq hU fun j => ?_⟩
  · refine eq_of_res_inf_eq hU fun i => ?_
    simp only [AddMonoidHom.mk'_apply]
    rw [hF, res_res, res_res,
      ← res_res (inf_le_left : W ⊓ U i ≤ W) (inf_le_inf_right _ h : W' ⊓ U i ≤ W ⊓ U i), hF,
      hloc_res, res_res]
  · refine eq_of_res_inf_eq hU fun i => ?_
    simp only [AddMonoidHom.mk'_apply]
    obtain ⟨p, hp⟩ := (he i _ (inf_le_right : W ⊓ U i ≤ U i)).2 (M.res inf_le_left s)
    rw [hF, res_add, res_smul, res_smul, res_smul, hF, ← hp, smul_smul, hloc, hloc, hD.res,
      hD.leibniz, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  · simp only [AddMonoidHom.mk'_apply]
    rw [hF, res_smul, hloc_eq j i _ inf_le_right inf_le_left, ← one_smul Γ(X, U i ⊓ U j)
      (M.res inf_le_left (e i)), hloc, smul_smul, mul_one, one_mul]
    have h1 : D (U i ⊓ U j) 1 = 0 := by
      have := hD.leibniz (U i ⊓ U j) 1 1
      simpa using this
    rw [h1, zero_add]

/-- Operators linear over functions on an invertible module are multiplication by a function. -/
theorem exists_eq_smul_of_linear (hM : M.IsInvertible)
    (hres : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M, W)), M.res h (a W s) = a W' (M.res h s))
    (hsmul : ∀ (W : X.Opens) (r : Γ(X, W)) (s : Γ(M, W)), a W (r • s) = r • a W s) :
    ∃ f : Γ(X, ⊤), ∀ (W : X.Opens) (s : Γ(M, W)),
      a W s = X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f • s := by
  obtain ⟨f, hf⟩ := exists_scalar (M := M) (P := ⊤)
    (fun z _ => let ⟨U, hz, e, he⟩ := hM.exists_isGenerator z; ⟨U, e, hz, le_top, he⟩)
    (fun W _ => { toFun := a W, map_add' := map_add (a W), map_smul' := hsmul W })
    fun _ h x => hres h x
  exact ⟨f, fun W s => hf W le_top s⟩

/-- Adding a function to a derivative gives a derivative. -/
theorem IsDerivativeAlong.add_smul (ha : IsDerivativeAlong D M a) (f : Γ(X, ⊤)) :
    IsDerivativeAlong D M fun W => a W + DistribSMul.toAddMonoidHom Γ(M, W)
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f) := by
  refine ⟨fun {W W'} h s => ?_, fun W r s => ?_⟩
  · simp only [AddMonoidHom.add_apply, DistribSMul.toAddMonoidHom_apply, res_add, ha.res, res_smul]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · simp only [AddMonoidHom.add_apply, DistribSMul.toAddMonoidHom_apply, ha.smul, smul_add,
      smul_comm r, add_assoc]

/-- Two derivatives along the same derivation differ by a function. -/
theorem IsDerivativeAlong.exists_sub_eq (hM : M.IsInvertible) (ha : IsDerivativeAlong D M a)
    (hb : IsDerivativeAlong D M b) :
    ∃ f : Γ(X, ⊤), ∀ (W : X.Opens) (s : Γ(M, W)),
      a W s - b W s = X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f • s := by
  obtain ⟨f, hf⟩ := exists_eq_smul_of_linear (a := fun W => a W - b W) hM
    (fun h s => by
      simp only [AddMonoidHom.sub_apply, ← ha.res h, ← hb.res h]
      exact map_sub (M.presheaf.map (homOfLE h).op).hom _ _)
    (fun W r s => by simp only [AddMonoidHom.sub_apply, ha.smul, hb.smul, smul_sub]; abel)
  exact ⟨f, hf⟩

/-- The commutator of derivatives along commuting derivations is multiplication by a function. -/
theorem IsDerivativeAlong.exists_comm_eq (hM : M.IsInvertible) (ha : IsDerivativeAlong D M a)
    (hb : IsDerivativeAlong D' M b) (hcomm : ∀ W r, D W (D' W r) = D' W (D W r)) :
    ∃ f : Γ(X, ⊤), ∀ (W : X.Opens) (s : Γ(M, W)),
      a W (b W s) - b W (a W s) = X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f • s := by
  obtain ⟨f, hf⟩ := exists_eq_smul_of_linear (a := fun W => (a W).comp (b W) - (b W).comp (a W)) hM
    (fun h s => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, ← hb.res h, ← ha.res h]
      exact map_sub (M.presheaf.map (homOfLE h).op).hom _ _)
    (fun W r s => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, ha.smul, hb.smul, map_add,
        smul_sub, hcomm]
      abel)
  exact ⟨f, hf⟩

end AlgebraicGeometry.Scheme.Modules

end
