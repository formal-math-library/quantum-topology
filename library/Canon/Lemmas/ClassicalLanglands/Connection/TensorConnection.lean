import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPairing
import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField

/-!
# The connection on a tensor product of line bundles

Functions on `A × T` are generated, up to localisation, by those pulled back from the factors. So a
natural biadditive family in which these functions move between the arguments is balanced, and the
Leibniz rule `∇ (s ⊗ t) = ∇ s ⊗ t + s ⊗ ∇ t` defines a connection on the target of a pairing of
line bundles with connections.

## Main results

* `ClassicalLanglands.isBalancedFamily_of_pullSection`: reduction to pulled back functions.
* `ClassicalLanglands.exists_connectionAlong_of_pairing`: the connection.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))}
  {M₁ M₂ M N : (A ⊗ T).left.Modules}

/-- A natural biadditive family in which the functions of both factors move between the arguments
is balanced. -/
theorem isBalancedFamily_of_pullSection {V₀ : (A ⊗ T).left.Opens}
    {F : ∀ W : (A ⊗ T).left.Opens, W ≤ V₀ → Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(N, W)}
    (hres : ∀ {W W' : (A ⊗ T).left.Opens} (hW : W ≤ V₀) (h : W' ≤ W) (s : Γ(M₁, W))
      (t : Γ(M₂, W)), N.res h (F W hW s t) = F W' (h.trans hW) (M₁.res h s) (M₂.res h t))
    (hfst : ∀ {U : A.left.Opens} {W : (A ⊗ T).left.Opens} (hW : W ≤ V₀)
      (h : W ≤ (fst A T).left ⁻¹ᵁ U) (a : Γ(A.left, U)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      F W hW (pullSection (fst A T) h a • s) t = F W hW s (pullSection (fst A T) h a • t))
    (hsnd : ∀ {U : T.left.Opens} {W : (A ⊗ T).left.Opens} (hW : W ≤ V₀)
      (h : W ≤ (snd A T).left ⁻¹ᵁ U) (a : Γ(T.left, U)) (s : Γ(M₁, W)) (t : Γ(M₂, W)),
      F W hW (pullSection (snd A T) h a • s) t = F W hW s (pullSection (snd A T) h a • t)) :
    IsBalancedFamily F := by
  refine ⟨hres, fun {W} hW r s t => ?_⟩
  have key : ∀ z : W, ∃ (D : (A ⊗ T).left.Opens) (hD : D ≤ W), z.1 ∈ D ∧
      ∀ (r : Γ((A ⊗ T).left, D)) (s : Γ(M₁, D)) (t : Γ(M₂, D)),
        F D (hD.trans hW) (r • s) t = F D (hD.trans hW) s (r • t) := by
    intro z
    obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
      (x := (CartesianMonoidalCategory.fst A T).left z.1) trivial
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
      (x := (CartesianMonoidalCategory.snd A T).left z.1) trivial
    obtain ⟨hB, hgen⟩ := closure_range_appLE_union_range_appLE hU hV
      (show IsPullback (CartesianMonoidalCategory.fst A T).left
        (CartesianMonoidalCategory.snd A T).left A.hom T.hom from IsPullback.of_hasPullback _ _) rfl
    obtain ⟨f, hfW, hzf⟩ := hB.exists_basicOpen_le ⟨z.1, z.2⟩ ⟨hzU, hzV⟩
    refine ⟨_, hfW, hzf, ?_⟩
    let D := (A ⊗ T).left.basicOpen f
    have hDW : D ≤ W := hfW
    let G : Subring Γ((A ⊗ T).left, D) :=
      { carrier := {r | ∀ (s : Γ(M₁, D)) (t : Γ(M₂, D)),
          F D (hDW.trans hW) (r • s) t = F D (hDW.trans hW) s (r • t)}
        one_mem' := fun s t => by rw [one_smul, one_smul]
        zero_mem' := fun s t => by
          rw [zero_smul, zero_smul, map_zero, map_zero, AddMonoidHom.zero_apply]
        add_mem' := fun {a b} ha hb s t => by
          rw [add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, ha, hb]
        neg_mem' := fun {a} ha s t => by
          rw [neg_smul, neg_smul, map_neg, map_neg, AddMonoidHom.neg_apply, ha]
        mul_mem' := fun {a b} ha hb s t => by rw [mul_smul, ha, hb, ← mul_smul, mul_comm] }
    let ρ := ((A ⊗ T).left.presheaf.map
      (homOfLE ((A ⊗ T).left.basicOpen_le f)).op).hom
    have hρ : ∀ a, ρ a ∈ G := fun a => by
      refine (Subring.closure_le (t := G.comap ρ)).2 ?_ (hgen ▸ Subring.mem_top a)
      intro b hb
      change ρ b ∈ G
      rcases hb with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · intro s t
        convert hfst (hDW.trans hW) (((A ⊗ T).left.basicOpen_le f).trans inf_le_left) c s t using 4 <;>
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) c
      · intro s t
        convert hsnd (hDW.trans hW) (((A ⊗ T).left.basicOpen_le f).trans inf_le_right) c s t using 4 <;>
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) c
    let := ρ.toAlgebra
    have : IsLocalization.Away f Γ((A ⊗ T).left, D) := hB.isLocalization_basicOpen f
    intro r
    change r ∈ G
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) r
    obtain ⟨u, hu⟩ : IsUnit (ρ (f ^ n)) := IsLocalization.map_units Γ((A ⊗ T).left, D)
      (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    have hinv : (↑u⁻¹ : Γ((A ⊗ T).left, D)) ∈ G := fun s t => by
      have h1 := (hu ▸ hρ (f ^ n) : (u : Γ((A ⊗ T).left, D)) ∈ G)
        ((↑u⁻¹ : Γ((A ⊗ T).left, D)) • s) ((↑u⁻¹ : Γ((A ⊗ T).left, D)) • t)
      rw [smul_smul, smul_smul, Units.mul_inv, one_smul, one_smul] at h1
      exact h1.symm
    have hr : r = ρ a * (↑u⁻¹ : Γ((A ⊗ T).left, D)) := by
      rw [Units.eq_mul_inv_iff_mul_eq, hu]
      exact ha
    rw [hr]
    exact mul_mem (hρ a) hinv
  choose D hD hzD hbal using key
  refine eq_of_forall_res_eq D hD (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzD _⟩) fun z => ?_
  rw [hres, hres, res_smul, res_smul]
  exact hbal z _ _ _

variable {β : ∀ W : (A ⊗ T).left.Opens, Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W)}

set_option maxHeartbeats 800000 in
-- morphisms into a product are slow to unify
/-- The Leibniz rule of a connection for functions pulled back from any open of `A`. -/
theorem connectionAlong_act_pullFst (C : ConnectionAlong (fst A T) (snd A T) M₁)
    {U U' : A.left.Opens} {W : (A ⊗ T).left.Opens} (h : W ≤ (fst A T).left ⁻¹ᵁ U)
    (h' : W ≤ (fst A T).left ⁻¹ᵁ U') (a : Γ(A.left, U')) (P : vectorFields A U) (s : Γ(M₁, W)) :
    C.act h P (pullSection (fst A T) h' a • s) =
      pullSection (fst A T) (show W ≤ (fst A T).left ⁻¹ᵁ (U ⊓ U') from fun _ hz => ⟨h hz, h' hz⟩)
          (vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ U' ≤ U) P)
            (restrictSections A (inf_le_right : U ⊓ U' ≤ U') a)) • s +
        pullSection (fst A T) h' a • C.act h P s := by
  have h'' : W ≤ (fst A T).left ⁻¹ᵁ (U ⊓ U') := fun _ hz => ⟨h hz, h' hz⟩
  have e : pullSection (fst A T) h'' (restrictSections A (inf_le_right : U ⊓ U' ≤ U') a) =
      pullSection (fst A T) h' a :=
    ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE inf_le_right).op) a
  rw [← e, ← C.act_restrict (inf_le_left : U ⊓ U' ≤ U) h'',
    ← C.act_restrict (inf_le_left : U ⊓ U' ≤ U) h'' P s, C.act_leibniz]

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- The Leibniz rule makes a connection on the target of a pairing of line bundles with
connections. -/
theorem exists_connectionAlong_of_pairing (hβ : IsGeneratorPairing β) (hM₁ : M₁.IsInvertible)
    (hM₂ : M₂.IsInvertible) (C₁ : ConnectionAlong (fst A T) (snd A T) M₁)
    (C₂ : ConnectionAlong (fst A T) (snd A T) M₂) :
    ∃ C : ConnectionAlong (fst A T) (snd A T) M,
      ∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
        (P : vectorFields A U) (s : Γ(M₁, V)) (t : Γ(M₂, V)),
        C.act h P (β V s t) = β V (C₁.act h P s) t + β V s (C₂.act h P t) := by
  let F : ∀ (U : A.left.Opens) (_ : vectorFields A U) (W : (A ⊗ T).left.Opens),
      W ≤ (fst A T).left ⁻¹ᵁ U → Γ(M₁, W) →+ Γ(M₂, W) →+ Γ(M, W) := fun U P W h =>
    (β W).comp (C₁.act h P) + (AddMonoidHom.compHom' (C₂.act h P)).comp (β W)
  have hFapply : ∀ U P W h s t,
      F U P W h s t = β W (C₁.act h P s) t + β W s (C₂.act h P t) := fun _ _ _ _ _ _ => rfl
  have hF : ∀ U P, IsBalancedFamily (F U P) := fun U P => by
    refine isBalancedFamily_of_pullSection (fun {W W'} hW i s t => ?_)
      (fun {U' W} hW h a s t => ?_) fun {U' W} hW h a s t => ?_
    · rw [hFapply, hFapply, res_add, hβ.res, hβ.res]
      exact congrArg₂ (fun x y => β W' x (M₂.res i t) + β W' (M₁.res i s) y)
        (C₁.act_map hW i P s) (C₂.act_map hW i P t)
    · simp only [hFapply, connectionAlong_act_pullFst, map_add, AddMonoidHom.add_apply,
        hβ.smul_left, hβ.smul_right]
      abel
    · simp only [hFapply, C₁.act_const hW h, C₂.act_const hW h, hβ.smul_left, hβ.smul_right]
  choose E hEres hEβ using fun U P => hβ.exists_extension hM₁ hM₂ (hF U P)
  -- two expressions in the action agree if they agree on products
  have hext : ∀ {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (_ : V ≤ (fst A T).left ⁻¹ᵁ U)
      (E₁ E₂ : ∀ W : (A ⊗ T).left.Opens, W ≤ V → Γ(M, W) →+ Γ(M, W)),
      (∀ {W W'} (hW : W ≤ V) (i : W' ≤ W) l, M.res i (E₁ W hW l) = E₁ W' (i.trans hW) (M.res i l)) →
      (∀ {W W'} (hW : W ≤ V) (i : W' ≤ W) l, M.res i (E₂ W hW l) = E₂ W' (i.trans hW) (M.res i l)) →
      (∀ W hW s t, E₁ W hW (β W s t) = E₂ W hW (β W s t)) →
      ∀ l, E₁ V le_rfl l = E₂ V le_rfl l :=
    fun _ E₁ E₂ h₁ h₂ h₃ l => hβ.ext hM₁ hM₂ h₁ h₂ h₃ _ le_rfl l
  refine ⟨{
    isPullback := C₁.isPullback
    act := fun {U V} h => AddMonoidHom.mk' (fun P => E U P V h) fun P Q => AddMonoidHom.ext fun l =>
      hext h (fun W i => E U (P + Q) W (i.trans h))
        (fun W i => E U P W (i.trans h) + E U Q W (i.trans h))
        (fun hW i l => hEres U _ _ i l)
        (fun hW i l => by simp only [AddMonoidHom.add_apply, res_add, hEres])
        (fun W hW s t => by
          simp only [AddMonoidHom.add_apply, hEβ, hFapply, map_add]
          abel) l
    act_map := fun h i P s => hEres _ P h i s
    act_restrict := fun {U U' V} hU h P l =>
      hext h (fun W i => E U' (restrictVectorField hU P) W (i.trans h))
        (fun W i => E U P W ((i.trans h).trans fun _ hz => hU hz))
        (fun hW i l => hEres _ _ _ i l) (fun hW i l => hEres _ _ _ i l)
        (fun W hW s t => by
          simp only [hEβ, hFapply, C₁.act_restrict, C₂.act_restrict]) l
    act_smul := fun {U V} h a P l =>
      hext h (fun W i => E U (a • P) W (i.trans h))
        (fun W i => (DistribSMul.toAddMonoidHom Γ(M, W) (pullSection (fst A T) (i.trans h) a)).comp
          (E U P W (i.trans h)))
        (fun hW i l => hEres _ _ _ i l)
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, res_smul, hEres]
          congr 1
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) a)
        (fun W hW s t => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, hEβ, hFapply,
            C₁.act_smul, C₂.act_smul, hβ.smul_left, hβ.smul_right, smul_add]) l
    act_leibniz := fun {U V} h a P l => by
      exact hext h
        (fun W i => (E U P W (i.trans h)).comp
          (DistribSMul.toAddMonoidHom Γ(M, W) (pullSection (fst A T) (i.trans h) a)))
        (fun W i => DistribSMul.toAddMonoidHom Γ(M, W)
            (pullSection (fst A T) (i.trans h) (vectorFieldApply P a)) +
          (DistribSMul.toAddMonoidHom Γ(M, W) (pullSection (fst A T) (i.trans h) a)).comp
          (E U P W (i.trans h)))
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, hEres, res_smul]
          congr 2
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) a)
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
            DistribSMul.toAddMonoidHom_apply, res_add, res_smul, hEres]
          congr 2
          all_goals exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) _)
        (fun W hW s t => by
          simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
            DistribSMul.toAddMonoidHom_apply]
          rw [← hβ.smul_left W (pullSection (fst A T) (hW.trans h) a) s t, hEβ, hEβ]
          simp only [hFapply, C₁.act_leibniz, map_add, AddMonoidHom.add_apply, hβ.smul_left,
            smul_add]
          abel) l
    act_const := fun {U V R} h hR r P l =>
      hext h
        (fun W i => (E U P W (i.trans h)).comp
          (DistribSMul.toAddMonoidHom Γ(M, W) (pullSection (snd A T) (i.trans hR) r)))
        (fun W i => (DistribSMul.toAddMonoidHom Γ(M, W) (pullSection (snd A T) (i.trans hR) r)).comp
          (E U P W (i.trans h)))
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, hEres, res_smul]
          congr 2
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) r)
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, res_smul, hEres]
          congr 1
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) r)
        (fun W hW s t => by
          simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
          rw [← hβ.smul_left W (pullSection (snd A T) (hW.trans hR) r) s t, hEβ, hEβ]
          simp only [hFapply, C₁.act_const _ (hW.trans hR), hβ.smul_left, smul_add]) l
    act_lie := fun {U V} h P Q l =>
      hext h (fun W i => E U ⁅P, Q⁆ W (i.trans h))
        (fun W i => (E U P W (i.trans h)).comp (E U Q W (i.trans h)) -
          (E U Q W (i.trans h)).comp (E U P W (i.trans h)))
        (fun hW i l => hEres _ _ _ i l)
        (fun {W W'} hW i l => by
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
          rw [show ∀ x y, M.res i (x - y) = M.res i x - M.res i y from
            map_sub (M.presheaf.map (homOfLE i).op).hom, hEres, hEres, hEres, hEres])
        (fun W hW s t => by
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hEβ, hFapply, map_add,
            C₁.act_lie, C₂.act_lie, map_sub, AddMonoidHom.sub_apply]
          abel) l }, fun U V h P s t => hEβ U P V h s t⟩

end ClassicalLanglands

end
