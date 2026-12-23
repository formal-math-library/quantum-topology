/-
Representations of the fundamental groupoid of a marked surface with boundary.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Surface.KernelCovering.Basic
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.TorusType
import Canon.Skein.Stated.Groupoid

/-!
# Representations of the groupoid of a marked surface

The fundamental group of a compact surface of genus `g` with `n + 1` boundary circles is free on
`2 g + n` loops. So a representation of the groupoid of a marked surface is given by the values of
these loops at one edge and of one path to each further edge.

## Main results

* `ComplementaryLemmas.nonempty_fundamentalGroup_mulEquiv`: the group is free.
* `ComplementaryLemmas.exists_bijective_map`: the representations of the groupoid.
* `ComplementaryLemmas.exists_bijective_map_torus`: those of a torus with one hole.
-/

open CategoryTheory Function Set Metric Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The fundamental group of a compact surface of genus `g` with `n + 1` boundary circles is free
on `2 g + n` loops. -/
theorem nonempty_fundamentalGroup_mulEquiv {B : Type*} [TopologicalSpace B] {g n : ℕ}
    (hB : Surface.IsOfType B g (n + 1) 0) (x : B) :
    Nonempty (FundamentalGroup B x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n)) := by
  obtain ⟨D, P, hD, hd, -, hP, ⟨e⟩⟩ := hB
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let O : Set (Surface.standard g) := (range fun k => D k 0)ᶜ
  have he : ∀ b, (e b : Surface.standard g) ∈ O := by
    rintro b ⟨k, hk⟩
    exact (e b).2 (Or.inl (mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, hk⟩))
  let κ : C(B, O) := ⟨fun b => ⟨e b, he b⟩, by fun_prop⟩
  obtain ⟨h, -⟩ := Surface.exists_homotopyEquiv_compl_balls (S := O) hD hd IsEmbedding.subtypeVal
    Subtype.range_coe κ
    (show IsEmbedding (Subtype.val ∘ e) from IsEmbedding.subtypeVal.comp e.isEmbedding) (by
      rw [show (fun z => ((κ z : O) : Surface.standard g)) = Subtype.val ∘ e from rfl, range_comp,
        e.range_coe, image_univ, Subtype.range_coe]
      simp)
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured (S := O)
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)) IsEmbedding.subtypeVal hD hd
    Subtype.range_coe (h x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv h x).trans ψ⟩

/-- In a category with isomorphisms `δ b` from `a` to all objects, where the monoid of the
endomorphisms of `a` is a free group, the representations in a group are given by the values of the
free generators and of the `δ b` with `b ≠ a`. -/
theorem bijective_map_of_mulEquiv {C : Type*} [Category C] {a : C} {ι : Type*}
    (ψ : End a ≃* FreeGroup ι) (δ : ∀ b, a ≅ b) (hδ : δ a = Iso.refl a) (G : Type*) [Group G] :
    Bijective fun ρ : C ⥤ SingleObj G =>
      ((fun i => ρ.map (ψ.symm (.of i)), fun b => ρ.map (δ b).hom) :
        (ι → G) × ({b // b ≠ a} → G)) := by
  classical
  have hcomp : ∀ (ρ : C ⥤ SingleObj G) {b c d : C} (f : b ⟶ c) (g : c ⟶ d),
      (ρ.map (f ≫ g) : G) = (ρ.map g : G) * ρ.map f := fun ρ _ _ _ f g => ρ.map_comp f g
  refine ⟨fun ρ ρ' h => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    let φ : (C ⥤ SingleObj G) → (End a →* G) := fun ρ =>
      { toFun := fun f => ρ.map f
        map_one' := ρ.map_id a
        map_mul' := fun f g => hcomp ρ g f }
    have h3 : φ ρ = φ ρ' := by
      have : (φ ρ).comp ψ.symm.toMonoidHom = (φ ρ').comp ψ.symm.toMonoidHom :=
        FreeGroup.ext_hom _ _ (congrFun h1)
      ext f
      simpa using DFunLike.congr_fun this (ψ f)
    have h4 : ∀ b, (ρ.map (δ b).hom : G) = ρ'.map (δ b).hom := fun b => by
      by_cases hb : b = a
      · subst hb
        rw [hδ]
        exact (ρ.map_id b).trans (ρ'.map_id b).symm
      · exact congrFun h2 ⟨b, hb⟩
    refine Functor.hext (fun _ => rfl) fun b c f => heq_of_eq ?_
    have h5 : ∀ ρ : C ⥤ SingleObj G, (ρ.map f : G) =
        (ρ.map (δ c).hom : G) * φ ρ ((δ b).hom ≫ f ≫ (δ c).inv) * (ρ.map (δ b).hom : G)⁻¹ :=
      fun ρ => by
        rw [eq_mul_inv_iff_mul_eq, ← hcomp]
        show _ = (ρ.map (δ c).hom : G) * ρ.map ((δ b).hom ≫ f ≫ (δ c).inv)
        rw [← hcomp]
        simp
    exact (h5 ρ).trans ((by rw [h3, h4, h4]) : _ = _) |>.trans (h5 ρ').symm
  · let w : C → G := fun b => if h : b = a then 1 else v.2 ⟨b, h⟩
    let φ : End a →* G := (FreeGroup.lift v.1).comp ψ.toMonoidHom
    have hφ : φ (𝟙 a) = 1 := map_one φ
    have hφm : ∀ x y : a ⟶ a, φ (x ≫ y) = φ y * φ x := fun x y => φ.map_mul y x
    let ρ : C ⥤ SingleObj G :=
      { obj := fun _ => SingleObj.star G
        map := fun {b c} f => w c * φ ((δ b).hom ≫ f ≫ (δ c).inv) * (w b)⁻¹
        map_id := fun b => by
          show w b * φ ((δ b).hom ≫ 𝟙 b ≫ (δ b).inv) * (w b)⁻¹ = 1
          rw [Category.id_comp, Iso.hom_inv_id, hφ, mul_one, mul_inv_cancel]
        map_comp := fun {b c d} f g => by
          show _ = w d * φ ((δ c).hom ≫ g ≫ (δ d).inv) * (w c)⁻¹ *
            (w c * φ ((δ b).hom ≫ f ≫ (δ c).inv) * (w b)⁻¹)
          rw [show (δ b).hom ≫ (f ≫ g) ≫ (δ d).inv = ((δ b).hom ≫ f ≫ (δ c).inv) ≫
            (δ c).hom ≫ g ≫ (δ d).inv by simp, hφm]
          group }
    have hwa : w a = 1 := dif_pos rfl
    refine ⟨ρ, Prod.ext (funext fun i => ?_) (funext fun b => ?_)⟩
    · show w a * φ ((δ a).hom ≫ ψ.symm (.of i) ≫ (δ a).inv) * (w a)⁻¹ = v.1 i
      rw [hwa, hδ]
      simp [φ]
    · show w b * φ ((δ a).hom ≫ (δ b).hom ≫ (δ b).inv) * (w a)⁻¹ = v.2 b
      rw [hwa, hδ, Iso.hom_inv_id, Category.comp_id, Iso.refl_hom, hφ]
      simp [w, b.2]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface J F}

/-- A representation of the groupoid of a marked surface of genus `g` with `n + 1` boundary circles
is given by the values of `2 g + n` loops at one edge and of one path to each further edge. -/
theorem exists_bijective_map {g n : ℕ} (hF : Surface.IsOfType F g (n + 1) 0)
    (a : S.FundamentalGroupoid) :
    ∃ (γ : (Fin g ⊕ Fin g) ⊕ Fin n → (a ⟶ a)) (δ : ∀ b, a ⟶ b), ∀ (G : Type*) [Group G],
      Bijective (β := ((Fin g ⊕ Fin g) ⊕ Fin n → G) × ({b // b ≠ a} → G))
        fun ρ : S.FundamentalGroupoid ⥤ SingleObj G =>
          (fun i => ρ.map (γ i), fun b => ρ.map (δ b)) := by
  classical
  have := Surface.IsOfType.pathConnectedSpace hF
  obtain ⟨ψ⟩ := nonempty_fundamentalGroup_mulEquiv hF (S.basepoint a)
  let e : End a ≃* FundamentalGroup F (S.basepoint a) :=
    { InducedCategory.homEquiv with map_mul' := fun _ _ => rfl }
  let δ : ∀ b, a ≅ b := fun b => if h : b = a then eqToIso h.symm else
    asIso (ArcMarkedSurface.pathClass (PathConnectedSpace.somePath (S.basepoint a) (S.basepoint b)))
  exact ⟨fun i => (e.trans ψ).symm (.of i), fun b => (δ b).hom, fun G _ =>
    bijective_map_of_mulEquiv (e.trans ψ) δ (dif_pos rfl) G⟩

/-- On a torus with one hole a representation is given by the values of two loops at one edge and of
one path to each further edge. -/
theorem exists_bijective_map_torus (hF : Surface.IsOfType F 1 1 0) (a : S.FundamentalGroupoid) :
    ∃ (α β : a ⟶ a) (δ : ∀ b, a ⟶ b), ∀ (G : Type*) [Group G],
      Bijective (β := (G × G) × ({b // b ≠ a} → G))
        fun ρ : S.FundamentalGroupoid ⥤ SingleObj G =>
          ((ρ.map α, ρ.map β), fun b => ρ.map (δ b)) := by
  obtain ⟨γ, δ, h⟩ := exists_bijective_map (n := 0) hF a
  refine ⟨γ (.inl (.inl 0)), γ (.inl (.inr 0)), δ, fun G _ => ?_⟩
  let e : ((Fin 1 ⊕ Fin 1) ⊕ Fin 0 → G) ≃ G × G :=
    ((Equiv.sumEmpty _ _).arrowCongr (Equiv.refl G)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.funUnique _ _).prodCongr (Equiv.funUnique _ _)))
  exact (e.prodCongr (Equiv.refl _)).bijective.comp (h G)

end ComplementaryLemmas
