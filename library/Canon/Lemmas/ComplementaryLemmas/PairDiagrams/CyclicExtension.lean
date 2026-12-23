import Canon.AlgebraicTopology.Quasicategory.Cocartesian
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.SSet.CompactIso
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Nerves of extensions of commutative groups

A surjective homomorphism `f : A → C` of commutative groups gives a coCartesian fibration of nerves
in which every edge is coCartesian. Its fibre is the nerve of the kernel, and every transport is the
identity of the kernel. So the fibres and the transports do not tell apart the extensions of `C` by
the same group, for instance those of a group of order two by a group of order two, whose nerves are
not equivalent.

## Main results

* `ComplementaryLemmas.CyclicExtension.isCocartesianFibration_nerveHom`
* `ComplementaryLemmas.CyclicExtension.kerIso`: the fibre is the nerve of the kernel.
* `ComplementaryLemmas.CyclicExtension.comp_kerIso_inv`: transports are identities of the kernel.
* `ComplementaryLemmas.CyclicExtension.not_isEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace ComplementaryLemmas.CyclicExtension

variable {A C : Type u} [CommGroup A] [CommGroup C] (f : A →* C)

/-- The map of nerves of a homomorphism of groups. -/
abbrev nerveHom : nerve (SingleObj A) ⟶ nerve (SingleObj C) :=
  nerveMap f.toFunctor

/-- Every edge of the nerve of a group is coCartesian for the map of nerves of a homomorphism. -/
theorem isCocartesianEdge_nerveHom (e : (nerve (SingleObj A)) _⦋1⦌) :
    IsCocartesianEdge (nerveHom f) e := by
  obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : ∀ ⦃z : SingleObj A⦄ (g : x ⟶ z) (w : f.toFunctor.obj y ⟶ f.toFunctor.obj z),
      f.toFunctor.map a ≫ w = f.toFunctor.map g →
        ∃! h : y ⟶ z, f.toFunctor.map h = w ∧ a ≫ h = g := fun z g w hw =>
    ⟨inv a ≫ g, ⟨by rw [f.toFunctor.map_comp, ← hw, ← Category.assoc, ← f.toFunctor.map_comp,
      IsIso.inv_hom_id, f.toFunctor.map_id, Category.id_comp], IsIso.hom_inv_id_assoc a g⟩,
      fun h hh => by rw [← hh.2, IsIso.inv_hom_id_assoc]⟩
  intro n σ τ hσ sq
  obtain ⟨l, hl₁, hl₂⟩ := InfinityCat.exists_lift_horn_zero_of_isCoCartesian f.toFunctor a h n σ τ
    sq.w _ hσ
  exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩

/-- The nerve of a group has one vertex. -/
theorem vertex_eq (x y : (nerve (SingleObj A)) _⦋0⦌) : x = y :=
  nerveEquiv.injective (Subsingleton.elim (α := PUnit) _ _)

/-- A surjective homomorphism of groups gives a coCartesian fibration of nerves. -/
theorem isCocartesianFibration_nerveHom (hf : Function.Surjective f) :
    IsCocartesianFibration (nerveHom f) := by
  refine ⟨(InfinityCat.innerFibration_nerveMap _).mem, fun x g hg => ?_⟩
  obtain ⟨s, t, c, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain ⟨a, ha⟩ := hf c
  refine ⟨ComposableArrows.mk₁ (X₀ := SingleObj.star A) (X₁ := SingleObj.star A) a, vertex_eq _ _,
    ?_, isCocartesianEdge_nerveHom f _⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ha.trans ((Category.id_comp c).symm.trans (congrArg _ (Category.comp_id c).symm))

/-- Functors to a group are equal when they agree on morphisms. -/
theorem functor_ext {J : Type*} [Category* J] {F G : J ⥤ SingleObj A}
    (h : ∀ {i j : J} (φ : i ⟶ j), (F.map φ : A) = G.map φ) : F = G :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun _ _ φ =>
    (h φ).trans ((Category.id_comp (G.map φ)).symm.trans
      (congrArg _ (Category.comp_id (G.map φ)).symm))

theorem map_eq_of_eq {J : Type*} [Category* J] {F G : J ⥤ SingleObj A} (h : F = G) {i j : J}
    (φ : i ⟶ j) : (F.map φ : A) = G.map φ := by
  subst h
  rfl

/-- The arrows of a constant simplex of the nerve of a group are `1`. -/
theorem const_app_map {X : SSet.{u}} (v : (nerve (SingleObj C)) _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (t : X.obj n) {i j : Fin (n.unop.len + 1)} (φ : i ⟶ j) :
    (((SSet.const v : X ⟶ nerve (SingleObj C)).app n t : ComposableArrows _ _).map φ : C) = 1 := by
  show (v : ComposableArrows _ 0).map _ = _
  exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans ((v : ComposableArrows _ 0).map_id _)

/-- The nerve of the kernel is the fibre of the map of nerves. -/
theorem isPullback_nerveHom_subtype (v : (nerve (SingleObj C)) _⦋0⦌) :
    IsPullback (nerveHom f.ker.subtype) (stdSimplex.isTerminalObj₀.from _) (nerveHom f)
      (SSet.const v) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun σ τ h => ?_, fun σ t h => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun σ => functor_ext fun φ => ?_
    exact (((σ : ComposableArrows _ _).map φ : f.ker)).2.trans (const_app_map v n _ φ).symm
  · exact functor_ext fun φ => Subtype.ext (map_eq_of_eq h.1 φ)
  · let σ' : ComposableArrows (SingleObj A) n.unop.len := σ
    have hσ {i j} (φ : i ⟶ j) : f (σ'.map φ : A) = 1 :=
      (map_eq_of_eq h φ).trans (const_app_map v n t φ)
    exact ⟨({ obj := fun _ => SingleObj.star _
              map := fun φ => ⟨(σ'.map φ : A), hσ φ⟩
              map_id := fun i => Subtype.ext (σ'.map_id i)
              map_comp := fun φ ψ => Subtype.ext (σ'.map_comp φ ψ) } :
      ComposableArrows (SingleObj f.ker) n.unop.len), functor_ext fun φ => rfl,
        (subsingleton_stdSimplex_zero n).elim _ _⟩

/-- The isomorphism of the nerve of the kernel with the fibre of the map of nerves. -/
noncomputable def kerIso (v : (nerve (SingleObj C)) _⦋0⦌) :
    nerve (SingleObj f.ker) ≅ fiber (nerveHom f) v :=
  (isPullback_nerveHom_subtype f v).isoPullback

/-- The isomorphism with the fibre is the inclusion of the kernel. -/
theorem kerIso_hom_fst (v : (nerve (SingleObj C)) _⦋0⦌) :
    (kerIso f v).hom ≫ pullback.fst _ _ = nerveHom f.ker.subtype :=
  IsPullback.isoPullback_hom_fst _

/-- The edge of an element of a group. -/
abbrev edge (a : A) : ComposableArrows (SingleObj A) 1 :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star A) (X₁ := SingleObj.star A) a

/-- The element of a group that an edge of its nerve is. -/
def edgeValue (e : (nerve (SingleObj A)) _⦋1⦌) : A :=
  (e : ComposableArrows (SingleObj A) 1).hom

theorem edgeValue_injective : Function.Injective (edgeValue (A := A)) := fun e e' h => by
  obtain ⟨_, _, a, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨_, _, a', rfl⟩ := ComposableArrows.mk₁_surjective e'
  exact congrArg (fun b : A => edge b) h

/-- The element of the long edge of a triangle is the product of those of the short edges. -/
theorem edgeValue_δ (τ : (nerve (SingleObj A)) _⦋2⦌) :
    edgeValue ((nerve (SingleObj A)).δ 1 τ) =
      edgeValue ((nerve (SingleObj A)).δ 2 τ) * edgeValue ((nerve (SingleObj A)).δ 0 τ) :=
  ((τ : ComposableArrows (SingleObj A) 2).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))).trans (mul_comm _ _)

theorem edgeValue_app_δ {Y : SSet.{u}} (H : Y ⟶ nerve (SingleObj A)) {z : Y _⦋2⦌}
    {e₀ e₁ e₂ : Y _⦋1⦌} (h₀ : Y.δ 0 z = e₀) (h₁ : Y.δ 1 z = e₁) (h₂ : Y.δ 2 z = e₂) :
    edgeValue (H.app _ e₁) = edgeValue (H.app _ e₂) * edgeValue (H.app _ e₀) := by
  subst h₀ h₁ h₂
  refine (congrArg edgeValue (NatTrans.naturality_apply H _ z)).trans ((edgeValue_δ _).trans ?_)
  exact congrArg₂ (fun x y => edgeValue x * edgeValue y) (NatTrans.naturality_apply H _ z).symm
    (NatTrans.naturality_apply H _ z).symm

/-- The edge of the standard 1-simplex from `0` to `1`. -/
abbrev longEdge : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

theorem δ_zero_σ_one : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 longEdge) =
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]).app _ longEdge :=
  SSet.stdSimplex.ext _ _ (by decide)

theorem δ_two_σ_zero : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 longEdge) =
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]).app _ longEdge :=
  SSet.stdSimplex.ext _ _ (by decide)

/-- The two ends of a homotopy of maps from a simplicial set with one vertex to the nerve of a
commutative group are equal. -/
theorem ι₀_comp_eq_ι₁_comp {X : SSet.{u}} [Subsingleton (X _⦋0⦌)]
    (H : X ⊗ Δ[1] ⟶ nerve (SingleObj A)) : ι₀ ≫ H = ι₁ ≫ H := by
  have key (e : X _⦋1⦌) : (ι₀ ≫ H).app _ e = (ι₁ ≫ H).app _ e := edgeValue_injective (by
    let d : (X ⊗ Δ[1]) _⦋1⦌ := (X.σ 0 (X.δ 0 e), longEdge)
    have h₁ := edgeValue_app_δ H (z := (X.σ 0 e, (Δ[1] : SSet.{u}).σ 1 longEdge))
      (e₀ := ι₁.app _ e) (e₁ := (e, longEdge)) (e₂ := d)
      (Prod.ext (X.δ_comp_σ_self_apply 0 e) δ_zero_σ_one)
      (Prod.ext (X.δ_comp_σ_succ_apply 0 e) (SSet.δ_comp_σ_self_apply 1 longEdge))
      (Prod.ext ((X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).trans
        (congrArg _ (Subsingleton.elim _ _))) (SSet.δ_comp_σ_succ_apply 1 longEdge))
    have h₂ := edgeValue_app_δ H (z := (X.σ 1 e, (Δ[1] : SSet.{u}).σ 0 longEdge))
      (e₀ := d) (e₁ := (e, longEdge)) (e₂ := ι₀.app _ e)
      (Prod.ext (X.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e)
        (SSet.δ_comp_σ_self_apply 0 longEdge))
      (Prod.ext (X.δ_comp_σ_self_apply 1 e) (SSet.δ_comp_σ_succ_apply 0 longEdge))
      (Prod.ext (X.δ_comp_σ_succ_apply 1 e) δ_two_σ_zero)
    exact mul_right_cancel ((h₂.symm.trans h₁).trans (mul_comm _ _)))
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine (StrictSegal.ofIsStrictSegal (nerve (SingleObj A))).spineInjective ?_
  show (nerve _).spine n _ = (nerve _).spine n _
  rw [← InfinityCat.spine_map_app, ← InfinityCat.spine_map_app]
  apply SSet.Path.ext
  · exact funext fun i => vertex_eq _ _
  · exact funext fun i => key _

theorem kerIso_inv_comp (v : (nerve (SingleObj C)) _⦋0⦌) :
    (kerIso f v).inv ≫ nerveHom f.ker.subtype = pullback.fst _ _ :=
  (Iso.inv_comp_eq _).2 (kerIso_hom_fst f v).symm

/-- Every transport between fibres along an edge is the identity of the kernel. -/
theorem comp_kerIso_inv {s t : (nerve (SingleObj C)) _⦋0⦌}
    (T : fiber (nerveHom f) s ⟶ fiber (nerveHom f) t)
    (H : fiber (nerveHom f) s ⊗ Δ[1] ⟶ nerve (SingleObj A)) (h₀ : ι₀ ≫ H = pullback.fst _ _)
    (h₁ : ι₁ ≫ H = T ≫ pullback.fst _ _) : T ≫ (kerIso f t).inv = (kerIso f s).inv := by
  have : Subsingleton ((fiber (nerveHom f) s) _⦋0⦌) :=
    ⟨fun x y => (injective_of_mono ((kerIso f s).inv.app _)) (vertex_eq _ _)⟩
  have h : T ≫ pullback.fst _ _ = pullback.fst _ _ :=
    h₁.symm.trans ((ι₀_comp_eq_ι₁_comp H).symm.trans h₀)
  rw [Iso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [h, Category.assoc, kerIso_hom_fst, kerIso_inv_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The nerves of the two groups of order four that are extensions of a group of order two by a
group of order two are not equivalent. -/
theorem not_isEquivalence (g : nerve (SingleObj (Multiplicative (ZMod 4))) ⟶
    nerve (SingleObj (Multiplicative (ZMod 2 × ZMod 2)))) : ¬ InfinityCat.IsEquivalence g := by
  rintro ⟨-, -, k, ⟨H, h₀, h₁, -⟩, -⟩
  have : Subsingleton ((nerve (SingleObj (Multiplicative (ZMod 4)))) _⦋0⦌) := ⟨vertex_eq⟩
  have hk : g ≫ k = 𝟙 _ := h₁.symm.trans ((ι₀_comp_eq_ι₁_comp H).symm.trans h₀)
  obtain ⟨G, hG⟩ := nerveFunctor.map_surjective (X := Cat.of (SingleObj (Multiplicative (ZMod 4))))
    (Y := Cat.of (SingleObj (Multiplicative (ZMod 2 × ZMod 2)))) g
  obtain ⟨φ, hφ⟩ := (SingleObj.mapHom _ _).surjective G.toFunctor
  have hg : nerveMap φ.toFunctor = g := (congrArg nerveMap hφ).trans hG
  have h2 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
  have h : φ (.ofAdd 2) = φ (.ofAdd 0) := (map_mul φ (.ofAdd 1) (.ofAdd 1)).trans
    ((h2 (φ (Multiplicative.ofAdd 1))).trans (map_one φ).symm)
  have key (a : Multiplicative (ZMod 4)) : edgeValue (k.app _ (edge (φ a))) = a := by
    have hφ : (nerveMap φ.toFunctor).app (op ⦋1⦌) (edge a) = edge (φ a) := edgeValue_injective rfl
    rw [← hφ]
    exact congrArg (fun m : _ ⟶ nerve (SingleObj (Multiplicative (ZMod 4))) =>
      edgeValue (m.app (op ⦋1⦌) (edge a))) (hg ▸ hk : nerveMap φ.toFunctor ≫ k = 𝟙 _)
  exact absurd
    ((key _).symm.trans ((congrArg (fun b => edgeValue (k.app _ (edge b))) h).trans (key _)))
    (by decide : (Multiplicative.ofAdd 2 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 0)

end ComplementaryLemmas.CyclicExtension
