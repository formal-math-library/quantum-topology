/-
The nerve of a finite group in a homotopy fibre.
-/
import Canon.FusionFieldTheory.Proofs.Powers.ColourSequence
import Canon.Lemmas.FusionFieldTheory.UniqueRootsKernel
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Endomorphism

/-!
# The nerve of a finite group in a homotopy fibre

Let `q : S ⟶ T` be a map of Kan complexes with `q s = t`, with `T` simply connected at `t`, and
let loops at `s` compose as a finite group. The loops of the fibre over them form an extension of
the group by the loops of loops of `T` modulo those of `S`. When the latter have unique roots of
the order of the group, the extension splits, so the nerve of the group maps into the fibre.

## Main results

* `FusionFieldTheory.exists_map_nerve_hoFiber`: **the map of the nerve into the fibre.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {S T : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex T] (q : S ⟶ T) {s : S _⦋0⦌}
  {t : T _⦋0⦌} (ht : q.app (op ⦋0⦌) s = t)

omit [SSet.KanComplex S] [SSet.KanComplex T] in
/-- The constant loop in the fibre is the point `s` with the constant path. -/
theorem loopsInFibre_app_constantLoop :
    (loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t) =
      SSet.yonedaEquiv (hoPullback.lift (a := (SSet.const s : Δ[0] ⟶ S)) (b := 𝟙 _) (f := q)
        (g := SSet.const t) (by rw [SSet.const_comp, ht, Category.id_comp])) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (loopsInFibre_ι q ht))).trans ?_
    exact (SSet.comp_const _ _).trans (hoPullback.lift_fst _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (loopsInFibre_path q ht))).trans ?_
    refine (hoPullback.lift_path _).trans (Eq.trans ?_ (hoPullback.lift_path _).symm)
    exact ((congrArg (· ≫ pathSpace.const T) ((SSet.const_comp _ _).trans
      (congrArg SSet.const ht))).symm.trans (Category.assoc _ _ _)).symm.trans
        (by rw [Category.id_comp]) |>.symm

/-- An automorphism of the constant loop comes from the loops of loops of `S`. -/
def IsFromSource (hA : IsSegalSpace (constSimplicialSpace (loopsAt t)))
    (a : Aut (⟨constantLoop t⟩ : HoPoint hA)) : Prop :=
  ∃ b : Δ[1] ⟶ loopsAt s, (∀ i, intervalVertex i ≫ b = SSet.const (constantLoop s)) ∧
    pathArrow (b ≫ loopsMap q ht) = HoPoint.arrow a.hom

/-- **The nerve of a finite group maps into the fibre.** The edge of an element goes to a path
over one homotopic to the loop at the inverse element. -/
theorem exists_map_nerve_hoFiber
    (hT : ∀ P : Δ[1] ⟶ T, (∀ i, intervalVertex i ≫ P = SSet.const t) →
      ∃ u : Δ[2] ⟶ T, SSet.stdSimplex.δ 2 ≫ u = P ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const t ∧
        SSet.stdSimplex.δ 1 ≫ u = SSet.const t)
    (hfill : ∀ m, 3 ≤ m → ∀ a : (∂Δ[m] : SSet.{0}) ⟶ hoFiber q t,
      ∃ g : Δ[m] ⟶ hoFiber q t, ∂Δ[m].ι ≫ g = a)
    {Γ : Type} [Group Γ] [Finite Γ] (hA : IsSegalSpace (constSimplicialSpace (loopsAt t)))
    (hcomm : ∀ a b : Aut (⟨constantLoop t⟩ : HoPoint hA), a * b = b * a)
    (hroot : ∀ a : Aut (⟨constantLoop t⟩ : HoPoint hA), ∃ x, x ^ Nat.card Γ = a)
    (htors : ∀ a : Aut (⟨constantLoop t⟩ : HoPoint hA),
      IsFromSource q ht hA (a ^ Nat.card Γ) → IsFromSource q ht hA a)
    (l : Γ → (Δ[1] ⟶ S)) (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ)))) :
    ∃ f : nerve (SingleObj Γ) ⟶ hoFiber q t,
      (f ≫ hoFiber.ι q t).app (op ⦋0⦌)
          ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Γ)) = s ∧
      ∀ γ : Γ, pathArrow (SSet.yonedaEquiv.symm ((f ≫ hoFiber.ι q t).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star Γ ⟶ SingleObj.star Γ from γ)))) =
          pathArrow (l γ⁻¹) := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoFiber q t) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (loopsAt t) := kanComplex_hoPullback _ _
  let hF : IsSegalSpace (constSimplicialSpace (hoFiber q t)) := isSegalSpace_const _
  let hS : IsSegalSpace (constSimplicialSpace S) := isSegalSpace_const _
  let J := HoPoint.map (hZ := hA) (hZ' := hF) (constSpaceMap (loopsInFibre q ht))
  let I := HoPoint.map (hZ := hF) (hZ' := hS) (constSpaceMap (hoFiber.ι q t))
  let Z : HoPoint hF := J.obj ⟨constantLoop t⟩
  have hι : (hoFiber.ι q t).app (op ⦋0⦌) Z.point = s := ι_app_loopsInFibre q ht
  let j : Aut (⟨constantLoop t⟩ : HoPoint hA) →* Aut Z := J.mapAut _
  let p : Aut Z →* Aut (I.obj Z) := I.mapAut _
  have hend : ∀ γ i, pathEnd (l γ) i = (I.obj Z).point := fun γ i ↦
    ((congrArg SSet.yonedaEquiv (hl γ i)).trans (SSet.yonedaEquiv_const _)).trans hι.symm
  choose a ha using fun γ ↦ HoPoint.exists_arrow_eq (hZ := hS) (pathArrow (l γ))
    (p := I.obj Z) (q := I.obj Z) (hend γ 0) (hend γ 1)
  have hiso : ∀ γ, IsIso (a γ) := fun γ ↦ HoPoint.isIso_constSpace _
  let ρ : Γ →* Aut (I.obj Z) := MonoidHom.mk' (fun γ ↦ asIso (a γ⁻¹)) fun γ δ ↦ by
    refine Iso.ext (Eq.symm ?_)
    refine (HoPoint.isComposite_arrow_iff (hZ := hS) _ _ _).1 ?_
    simp only [asIso_hom, ha, mul_inv_rev]
    exact hmul δ⁻¹ γ⁻¹
  -- the extension
  let U : Subgroup (Aut Z × Γ) :=
    MonoidHom.eqLocus (p.comp (MonoidHom.fst (Aut Z) Γ)) (ρ.comp (MonoidHom.snd (Aut Z) Γ))
  let π : U →* Γ := (MonoidHom.snd (Aut Z) Γ).comp U.subtype
  have hU : ∀ {u : Aut Z} {γ : Γ}, (u, γ) ∈ U ↔ p u = ρ γ := Iff.rfl
  have hsurj : Function.Surjective π := fun γ ↦ by
    obtain ⟨L, hL, hLl⟩ := exists_hoFiber_loop q s ht hT (l γ⁻¹) (hl _)
    obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := hF) (pathArrow L) (p := Z) (q := Z)
      (((congrArg SSet.yonedaEquiv (hL 0)).trans (SSet.yonedaEquiv_const _)).trans
        (loopsInFibre_app_constantLoop q ht).symm)
      (((congrArg SSet.yonedaEquiv (hL 1)).trans (SSet.yonedaEquiv_const _)).trans
        (loopsInFibre_app_constantLoop q ht).symm)
    have := HoPoint.isIso_constSpace v
    refine ⟨⟨(asIso v, γ), hU.2 (Iso.ext (HoPoint.arrow_injective ?_))⟩, rfl⟩
    exact (HoPoint.arrow_map _ _).trans ((congrArg (fun w ↦ HoArrow.map _ w) hv).trans
      (((pathArrow_map _ _).trans (congrArg pathArrow hLl)).trans (ha _).symm))
  have hone : HoPoint.arrow (𝟙 Z) = HoArrow.id Z.point := HoPoint.arrow_id _
  have hloop : ∀ (x : Aut (⟨constantLoop t⟩ : HoPoint hA)), ∃ P : Δ[1] ⟶ loopsAt t,
      (∀ i, intervalVertex i ≫ P = SSet.const (constantLoop t)) ∧
        pathArrow P = HoPoint.arrow x.hom := fun x ↦ by
    obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq (HoPoint.arrow x.hom)
    exact ⟨P, Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩, hP⟩
  have hker : ∀ x, IsFromSource q ht hA x ↔ j x = 1 := fun x ↦ by
    obtain ⟨P, hP, hPx⟩ := hloop x
    have hjx : HoPoint.arrow (j x).hom = pathArrow (P ≫ loopsInFibre q ht) :=
      ((HoPoint.arrow_map _ _).trans (congrArg (fun w ↦ HoArrow.map _ w) hPx.symm)).trans
        (pathArrow_map _ _)
    refine ⟨fun ⟨b, hb, hbx⟩ ↦ Iso.ext (HoPoint.arrow_injective ?_), fun h ↦ ?_⟩
    · rw [hjx, ← pathArrow_map, hPx, ← hbx, pathArrow_map, Category.assoc,
        pathArrow_loopsMap_loopsInFibre q ht b hb]
      exact hone.symm
    · obtain ⟨b, hb, hbP⟩ := exists_loopsMap_eq q ht P hP
        (by rw [← hjx, h]; exact hone)
      exact ⟨b, hb, hbP.trans hPx⟩
  have hrange : ∀ u : π.ker, ∃ x, j x = (u : U).1.1 := fun u ↦ by
    have hu : p (u : U).1.1 = 1 := by
      rw [hU.1 (u : U).2, show (u : U).1.2 = 1 from u.2, map_one]
    obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq
      (K := hoFiber q t) (HoPoint.arrow ((u : U).1.1).hom)
    obtain ⟨Q, hQ, hQP⟩ := exists_loopsInFibre_eq q ht P (Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩) (by
      refine ((pathArrow_map _ _).symm.trans ((congrArg (fun w ↦ HoArrow.map _ w) hP).trans
        (HoPoint.arrow_map (hZ' := hS) _ _).symm)).trans ?_
      exact (congrArg (fun w : Aut (I.obj Z) ↦ HoPoint.arrow w.hom) hu).trans
        ((HoPoint.arrow_id _).trans (congrArg HoArrow.id hι)))
    obtain ⟨x, hx⟩ := HoPoint.exists_arrow_eq (hZ := hA) (pathArrow Q) (p := ⟨constantLoop t⟩)
      (q := ⟨constantLoop t⟩) ((congrArg SSet.yonedaEquiv (hQ 0)).trans (SSet.yonedaEquiv_const _))
      ((congrArg SSet.yonedaEquiv (hQ 1)).trans (SSet.yonedaEquiv_const _))
    have := HoPoint.isIso_constSpace x
    refine ⟨asIso x, Iso.ext (HoPoint.arrow_injective ?_)⟩
    exact (HoPoint.arrow_map _ _).trans ((congrArg (fun w ↦ HoArrow.map _ w) hx).trans
      ((pathArrow_map _ _).trans (hQP.trans hP)))
  have hext : ∀ u v : π.ker, (u : U).1.1 = (v : U).1.1 → u = v := fun u v h ↦
    Subtype.ext (Subtype.ext (Prod.ext h ((show (u : U).1.2 = 1 from u.2).trans
      (show (v : U).1.2 = 1 from v.2).symm)))
  let _ : CommMonoid (Aut (⟨constantLoop t⟩ : HoPoint hA)) :=
    { (inferInstance : Monoid (Aut (⟨constantLoop t⟩ : HoPoint hA))) with mul_comm := hcomm }
  have hc : ∀ u v : π.ker, u * v = v * u := fun u v ↦ by
    obtain ⟨x, hx⟩ := hrange u
    obtain ⟨y, hy⟩ := hrange v
    refine hext _ _ ?_
    change (u : U).1.1 * (v : U).1.1 = (v : U).1.1 * (u : U).1.1
    rw [← hx, ← hy, ← map_mul, ← map_mul, hcomm]
  have hpow : ∀ (u : π.ker) (n : ℕ), ((u ^ n : π.ker) : U).1.1 = (u : U).1.1 ^ n := fun u n ↦ by
    simp
  have hn : Function.Bijective fun u : π.ker ↦ u ^ Nat.card Γ := by
    let _ : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := hc }
    change Function.Bijective (powMonoidHom (α := π.ker) (Nat.card Γ))
    refine ⟨(injective_iff_map_eq_one _).2 fun u hu ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hrange u
      have hu' : (u ^ Nat.card Γ : π.ker) = 1 := hu
      have h1 : j (x ^ Nat.card Γ) = 1 := by
        rw [map_pow, hx, ← hpow, hu']
        rfl
      exact hext _ _ (hx.symm.trans ((hker x).1 (htors x ((hker _).2 h1))))
    · obtain ⟨x, hx⟩ := hrange u
      obtain ⟨y, hy⟩ := hroot x
      have hy' : p (j y) = ρ 1 := by
        rw [map_one]
        obtain ⟨P, hP, hPy⟩ := hloop y
        refine Iso.ext (HoPoint.arrow_injective ?_)
        refine ((HoPoint.arrow_map _ _).trans (congrArg (fun w ↦ HoArrow.map _ w)
          (((HoPoint.arrow_map _ _).trans (congrArg (fun w ↦ HoArrow.map _ w) hPy.symm)).trans
            (pathArrow_map _ _)))).trans ?_
        rw [pathArrow_map]
        refine (congrArg pathArrow ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·)
          (loopsInFibre_ι q ht)).trans (SSet.comp_const _ _)))).trans ?_
        exact (pathArrow_const _).trans ((congrArg HoArrow.id hι.symm).trans
          (HoPoint.arrow_id _).symm)
      refine ⟨⟨⟨(j y, 1), hU.2 hy'⟩, rfl⟩, hext _ _ ?_⟩
      refine (hpow _ _).trans ?_
      rw [← map_pow, hy, hx]
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_bijective_pow hsurj hc hn
  -- the lifts of the loops
  choose L hL₀ hL₁ hL using fun γ : Γ ↦ exists_pathArrow_eq
    (K := hoFiber q t) (HoPoint.arrow (σ γ⁻¹).1.1.hom)
  have hLmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (L γ)) (pathArrow (L δ))
      (pathArrow (L (γ * δ))) := fun γ δ ↦ by
    rw [hL, hL, hL]
    refine (HoPoint.isComposite_arrow_iff _ _ _).2 ?_
    rw [mul_inv_rev, map_mul]
    rfl
  obtain ⟨f, hf₀, hf⟩ := exists_map_nerve (K := hoFiber q t) Z.point L
    (fun γ ↦ Fin.forall_fin_two.2 ⟨hL₀ γ, hL₁ γ⟩)
    hLmul hfill
  refine ⟨f, (congrArg ((hoFiber.ι q t).app (op ⦋0⦌)) hf₀).trans hι, fun γ ↦ ?_⟩
  have hσγ : p (σ γ).1.1 = ρ γ :=
    (hU.1 (σ γ).2).trans (congrArg ρ (DFunLike.congr_fun hσ γ))
  have hfι : ∀ w : (nerve (SingleObj Γ)) _⦋1⦌, SSet.yonedaEquiv.symm
      ((f ≫ hoFiber.ι q t).app (op ⦋1⦌) w) =
        SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w) ≫ hoFiber.ι q t := fun w ↦ by
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine (congrArg pathArrow (hfι _)).trans ((pathArrow_map _ _).symm.trans
    ((congrArg (fun w ↦ HoArrow.map _ w) ((hf γ).trans (hL γ⁻¹))).trans ?_))
  rw [inv_inv, ← HoPoint.arrow_map (hZ' := hS)]
  exact (congrArg (fun w : Aut (I.obj Z) ↦ HoPoint.arrow w.hom) hσγ).trans (ha γ⁻¹)

end FusionFieldTheory
