import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Gluing of the points of a torsor along faithfully flat maps

A map `π : E ⟶ X` of functors on commutative `k`-algebras glues (`ComplementaryLemmas.Torsor.Glues π`)
when, for every faithfully flat `R → S` and every point `x` of `X` over `R`, a point of `E` over `S`
above `x` whose images under any two maps from `S` that agree on `R` are equal comes from exactly
one point over `R` above `x`.  This is the fpqc sheaf condition on the fibres of `π`.

## Main results

* `ComplementaryLemmas.Torsor.bijective_app`: an equivariant map of torsors under a group whose points glue
  is bijective.
* `ComplementaryLemmas.Torsor.bijective_app_of_subsingleton`: a torsor under the trivial group is its base.
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] {E F X : CommAlgCat.{u} k ⥤ Type u} {π : E ⟶ X} {ρ : F ⟶ X}

/-- Two points above the same point of the base that agree after a faithfully flat map are
equal. -/
theorem Glues.eq_of_map_eq (hπ : Glues π) {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {e e' : E.obj R} (h : π.app R e = π.app R e')
    (hm : E.map φ e = E.map φ e') : e = e' := by
  have hx : π.app S (E.map φ e') = X.map φ (π.app R e') := NatTrans.naturality_apply π φ e'
  obtain ⟨e₀, -, hu⟩ := hπ φ hφ (π.app R e') (E.map φ e') hx fun T a b hab ↦ by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hab]
  exact (hu e ⟨h, hm⟩).trans (hu e' ⟨rfl, rfl⟩).symm

/-- A composite of faithfully flat maps is faithfully flat. -/
theorem faithfullyFlat_comp {R S T : CommAlgCat.{u} k} {φ : R ⟶ S} {ψ : S ⟶ T}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) (hψ : ψ.hom.toRingHom.FaithfullyFlat) :
    (φ ≫ ψ).hom.toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition φ.hom.toRingHom ψ.hom.toRingHom hφ hψ

variable (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [∀ R, MulAction (G.obj R) (E.obj R)]
  [∀ R, MulAction (G.obj R) (F.obj R)]

/-- After a faithfully flat map the group acts simply transitively on the points of a torsor above
a given point of the base. -/
theorem exists_existsUnique_smul_eq [IsTorsor G ρ] (R : CommAlgCat.{u} k) (x : X.obj R) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.FaithfullyFlat ∧
      (∃ q : F.obj S, ρ.app S q = X.map φ x) ∧
      ∀ (T : CommAlgCat.{u} k) (ψ : S ⟶ T) (q q' : F.obj T), ρ.app T q = X.map (φ ≫ ψ) x →
        ρ.app T q' = X.map (φ ≫ ψ) x → ∃! g : G.obj T, g • q = q' := by
  obtain ⟨S, φ, hφ, q₀, hq₀, hu⟩ := IsTorsor.locallyTrivial (G := G) (π := ρ) R x
  refine ⟨S, φ, hφ, ⟨q₀, hq₀⟩, fun T ψ q q' hq hq' ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := hu T ψ q hq
  obtain ⟨d, hd, hd'⟩ := hu T ψ q' hq'
  refine ⟨d * c⁻¹, ?_, fun g hg ↦ ?_⟩
  · change (d * c⁻¹) • q = q'
    rw [← hc, smul_smul, inv_mul_cancel_right]
    exact hd
  · have h : g * c = d := hd' _ (by
      change (g * c) • _ = q'
      rw [mul_smul]
      exact (congrArg (g • ·) hc).trans hg)
    rw [← h, mul_inv_cancel_right]

/-- Any two torsors over the same base are split by a common faithfully flat map. -/
theorem exists_existsUnique_smul_eq_pair [IsTorsor G π] [IsTorsor G ρ] (R : CommAlgCat.{u} k)
    (x : X.obj R) : ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.FaithfullyFlat ∧
      (∃ p : E.obj S, π.app S p = X.map φ x) ∧
      (∀ p p' : E.obj S, π.app S p = X.map φ x → π.app S p' = X.map φ x →
        ∃! g : G.obj S, g • p = p') ∧
      ∀ q q' : F.obj S, ρ.app S q = X.map φ x → ρ.app S q' = X.map φ x →
        ∃! g : G.obj S, g • q = q' := by
  obtain ⟨S, φ, hφ, ⟨p, hp⟩, hS⟩ := exists_existsUnique_smul_eq G (ρ := π) R x
  obtain ⟨T, ψ, hψ, -, hT⟩ := exists_existsUnique_smul_eq G (ρ := ρ) S (X.map φ x)
  refine ⟨T, φ ≫ ψ, faithfullyFlat_comp hφ hψ, ⟨E.map ψ p, ?_⟩, hS T ψ, fun q q' hq hq' ↦ ?_⟩
  · rw [Functor.map_comp_apply, ← hp]
    exact NatTrans.naturality_apply π ψ p
  · refine hT T (𝟙 T) q q' ?_ ?_
    · rw [Category.comp_id, ← Functor.map_comp_apply, hq]
    · rw [Category.comp_id, ← Functor.map_comp_apply, hq']

/-- An equivariant map of torsors over the same base under a group whose points glue is bijective on
points. -/
theorem bijective_app [hE : IsTorsor G π] [hF : IsTorsor G ρ]
    (hG : GluesPoints (G ⋙ forget GrpCat.{u})) {f : E ⟶ F} (hf : f ≫ ρ = π)
    (hsmul : ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (e : E.obj R),
      f.app R (g • e) = g • f.app R e) (R : CommAlgCat.{u} k) :
    Function.Bijective (f.app R) := by
  have hπ := hE.glues hG
  have hρ := hF.glues hG
  have hfρ : ∀ {R} (e : E.obj R), ρ.app R (f.app R e) = π.app R e := fun {R} e ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hf R) e
  have hinj : ∀ R, Function.Injective (f.app R) := fun R e e' h ↦ by
    have hx : π.app R e = π.app R e' := by rw [← hfρ, h, hfρ]
    obtain ⟨S, φ, hφ, -, hS, hT⟩ :=
      exists_existsUnique_smul_eq_pair G (π := π) (ρ := ρ) R (π.app R e')
    refine hπ.eq_of_map_eq hφ hx ?_
    have hn : ∀ p : E.obj R, π.app S (E.map φ p) = X.map φ (π.app R p) :=
      fun p ↦ NatTrans.naturality_apply π _ p
    have hfn : ∀ p : E.obj R, f.app S (E.map φ p) = F.map φ (f.app R p) :=
      fun p ↦ NatTrans.naturality_apply f _ p
    obtain ⟨g, hg, -⟩ := hS _ _ ((hn e).trans (congrArg _ hx)) (hn e')
    have hb : ρ.app S (f.app S (E.map φ e)) = X.map φ (π.app R e') := by rw [hfρ, hn, hx]
    have hg' : g • f.app S (E.map φ e) = f.app S (E.map φ e) := by
      rw [← hsmul, show g • E.map φ e = E.map φ e' from hg, hfn, hfn, h]
    rw [← show g • E.map φ e = E.map φ e' from hg, (hT _ _ hb hb).unique hg' (one_smul _ _),
      one_smul]
  refine ⟨hinj R, fun q ↦ ?_⟩
  obtain ⟨S, φ, hφ, ⟨p, hp⟩, -, hT⟩ :=
    exists_existsUnique_smul_eq_pair G (π := π) (ρ := ρ) R (ρ.app R q)
  have hn : ρ.app S (F.map φ q) = X.map φ (ρ.app R q) := NatTrans.naturality_apply ρ _ q
  obtain ⟨g, hg, -⟩ := hT (f.app S p) (F.map φ q) ((hfρ p).trans hp) hn
  have hgp : f.app S (g • p) = F.map φ q := (hsmul S g p).trans hg
  have hx : π.app S (g • p) = X.map φ (ρ.app R q) := (IsTorsor.app_smul g p).trans hp
  obtain ⟨e, ⟨he, he'⟩, -⟩ := hπ φ hφ _ _ hx fun T a b hab ↦ hinj T <| by
    have ha : ∀ c : S ⟶ T, f.app T (E.map c (g • p)) = F.map (φ ≫ c) q := fun c ↦ by
      rw [Functor.map_comp_apply, ← hgp]
      exact NatTrans.naturality_apply f c _
    rw [ha, ha, hab]
  refine ⟨e, hρ.eq_of_map_eq hφ ((hfρ e).trans he) ?_⟩
  rw [← hgp, ← he']
  exact (NatTrans.naturality_apply f φ e).symm

/-- A torsor under the trivial group is its base. -/
theorem bijective_app_of_subsingleton [∀ R, Subsingleton (G.obj R)] [IsTorsor G π]
    (R : CommAlgCat.{u} k) : Function.Bijective (π.app R) := by
  have hπ : Glues π := IsTorsor.glues (G := G) fun R S φ _ g _ ↦
    ⟨1, Subsingleton.elim (α := G.obj S) _ _, fun _ _ ↦ Subsingleton.elim (α := G.obj R) _ _⟩
  have key : ∀ (x : X.obj R), ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      φ.hom.toRingHom.FaithfullyFlat ∧ (∃ q : E.obj S, π.app S q = X.map φ x) ∧
      ∀ (T : CommAlgCat.{u} k) (ψ : S ⟶ T) (q q' : E.obj T), π.app T q = X.map (φ ≫ ψ) x →
        π.app T q' = X.map (φ ≫ ψ) x → q = q' := fun x ↦ by
    obtain ⟨S, φ, hφ, hq, hS⟩ := exists_existsUnique_smul_eq G (ρ := π) R x
    refine ⟨S, φ, hφ, hq, fun T ψ q q' h h' ↦ ?_⟩
    obtain ⟨g, hg, -⟩ := hS T ψ q q' h h'
    rwa [Subsingleton.elim g 1, one_smul] at hg
  have hn : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
      π.app S (E.map φ p) = X.map φ (π.app R p) := fun φ p ↦ NatTrans.naturality_apply π φ p
  refine ⟨fun e e' h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨S, φ, hφ, -, hS⟩ := key (π.app R e')
    refine hπ.eq_of_map_eq hφ h (hS S (𝟙 S) _ _ ?_ ?_)
    · rw [hn, h, Category.comp_id]
    · rw [hn, Category.comp_id]
  · obtain ⟨S, φ, hφ, ⟨q, hq⟩, hS⟩ := key x
    obtain ⟨e, ⟨he, -⟩, -⟩ := hπ φ hφ x q hq fun T a b hab ↦ hS T a _ _
      (by rw [hn, hq, Functor.map_comp_apply]) (by rw [hn, hq, hab, Functor.map_comp_apply])
    exact ⟨e, he⟩

end ComplementaryLemmas.Torsor
