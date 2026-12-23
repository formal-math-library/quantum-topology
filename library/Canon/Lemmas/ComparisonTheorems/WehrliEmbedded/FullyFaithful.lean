/-
Forgetting the embedding is a bijection on morphisms.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.AddSphere
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasis
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscPieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalInstance

/-!
# Forgetting the embedding is a bijection on morphisms

Let a functor from Wehrli's category of embedded decorated cobordisms to his category of abstract
ones forget the embedding.  If the morphisms between two curves are spanned by the surfaces that
consist of fixed disjoint discs, with at most one dot on each, and of a sphere with an odd number of
dots beside them, then the functor is a bijection on these morphisms: it takes this family to the
basis of families of disks.

## Main results

* `ComparisonTheorems.WehrliEmbedded.bijective_of_basis`: linear maps that take a spanning family to a
  basis.
* `ComparisonTheorems.WehrliEmbedded.ForgetsEmbedding.bijective_map_of_lids`: the functor on morphisms,
  for a surface whose components are known by the lids on them.
-/

open Set Metric Function Topology CategoryTheory BarNatan BarNatan.CylinderCobordism FurtherNotions
open KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ}

/-- A linear map that takes a spanning family to a basis is bijective. -/
theorem bijective_of_basis {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (b : Module.Basis ι R W) {v : ι → V}
    (hv : ⊤ ≤ Submodule.span R (range v)) (h : ∀ i, f (v i) = b i) : Bijective f := by
  have h1 : f ∘ₗ b.constr R v = LinearMap.id := b.ext fun i => by
    rw [LinearMap.comp_apply, b.constr_basis, h, LinearMap.id_apply]
  have h2 : LeftInverse f (b.constr R v) := LinearMap.congr_fun h1
  have h3 : Surjective (b.constr R v) :=
    LinearMap.range_eq_top.1 (top_unique (by rwa [b.constr_range]))
  exact ⟨(h2.rightInverse_of_surjective h3).injective, h2.surjective⟩

/-- A sphere with `2 * n + 1` dots may be replaced by `n` spheres with three dots. -/
theorem homMk_addClosed_zero {X Y : Smoothing k} (C : DottedCobordism X Y) (n : ℕ) :
    CobEll.homMk (C.addClosed 0 (2 * n + 1)) =
      CobEll.homMk (C.withClosed (Multiset.replicate n (0, 3) + C.closed)) := by
  induction n generalizing C with
  | zero => exact (CobEll.homMk_addClosed_zero_one C).trans (by simp [DottedCobordism.withClosed])
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, homMk_addClosed_add_two,
      Checks.DoubleDots.addClosed_comm, ih, Multiset.replicate_succ, Multiset.cons_add,
      ← Multiset.add_cons]
    rfl

variable {p : Fin k → ℂ} {F : EmbeddedCobEll (range p) ⥤ CobEll k}

/-- **A functor that forgets the embedding is a bijection on morphisms** that are spanned by a
surface with dots on some of its lids, and a sphere with an odd number of dots, if every component
of the surface is contractible and contains exactly one lid. -/
theorem ForgetsEmbedding.bijective_map_of_lids (hF : ForgetsEmbedding p F) [F.Linear (ZMod 2)]
    (hp : Injective p) {O O' : EmbeddedCobEll (range p)} {A : Set (ℂ × ℝ)} {ι : Type*}
    {D : ι → Set (ℂ × ℝ)} (hD : ∀ i, IsPreconnected (D i)) (hDA : ∀ i, D i ⊆ A)
    (hA : ∀ K ∈ pieces A, ContractibleSpace K ∧ ∃! i, D i ⊆ K) {x : ι → ℂ × ℝ}
    (hx : ∀ i, x i ∈ D i) {E : Set ι → DecoratedCobordism (range p) O.curve O'.curve}
    (hE : ∀ s, (E s).surface = A) (hEx : ∀ s, (E s).dots = x '' s)
    {τ : Set ι → ℕ → DecoratedCobordism (range p) O.curve O'.curve}
    (hτ : ∀ s n, ∃ e, (localTheory O O').AddsSphere (E s) e (2 * n + 1) (τ s n))
    (hspan : ∀ X, EmbeddedCobEll.homMk X ∈ AddSubgroup.closure
      {v : O ⟶ O' | ∃ s n, EmbeddedCobEll.homMk (τ s n) = v}) :
    Bijective (F.map : (O ⟶ O') → (F.obj O ⟶ F.obj O')) := by
  obtain ⟨_, γ, hγ, hF⟩ := hF
  obtain ⟨σ, hσ⟩ := exists_equiv_isDisks_of_lids hp (hγ O) (hγ O') (hE ∅ ▸ (E ∅).isCobordism) hD hDA
    hA hx
  -- the functor on the family
  have hFτ : ∀ s n, F.map (EmbeddedCobEll.homMk (τ s n)) = diskMor (σ s, n) := fun s n => by
    have h0 : Records p (γ O) (γ O') (E s).surface (E s).dots (σ s).1 := by
      rw [hE, hEx]
      exact hσ s
    obtain ⟨e, he⟩ := hτ s n
    obtain ⟨P, -, hn, hl⟩ := he.looksLike
    have he0 := LocalTheory.looksLike_empty he.disjoint
    have h1 := h0.addSphere (hγ O) (hγ O') (τ s n).isCobordism (τ s n).dots_subset_surface
      he.isWindow.isOpenEmbedding (interior_solidCylinder ▸ he.isWindow.range_subset) hl.1 he0.1
      he.agreeOff.1.symm he.agreeOff.2.symm (d := 2 * n + 1) (by
        have h2 : e ⁻¹' (τ s n).dots = P := hl.2
        rw [h2, ← (finite_of_ncard_ne_zero (by omega)).cast_ncard_eq, hn])
    obtain ⟨C, hC, h⟩ := hF O O' (τ s n)
    rw [h, hC.unique (hγ O) (hγ O') h1]
    refine (homMk_addClosed_zero _ n).trans ?_
    rw [(σ s).2.1, add_zero]
    rfl
  let b := (diskBasis (smoothing (F.obj O)) (smoothing (F.obj O'))).reindex
    (σ.prodCongr (Equiv.refl ℕ)).symm
  have hb : ∀ x, b x = diskMor (σ x.1, x.2) := fun x =>
    (Module.Basis.reindex_apply _ _ _).trans (diskBasis_apply _)
  refine bijective_of_basis (F.mapLinearMap (ZMod 2)) b
    (v := fun x : Set ι × ℕ => EmbeddedCobEll.homMk (τ x.1 x.2)) ?_ fun x =>
      (hFτ x.1 x.2).trans (hb x).symm
  intro f _
  refine Submodule.span_le.2 (range_subset_iff.2 fun X => ?_) (EmbeddedCobEll.mem_span_homMk f)
  have h1 : AddSubgroup.closure {v : O ⟶ O' | ∃ s n, EmbeddedCobEll.homMk (τ s n) = v} ≤
      (Submodule.span (ZMod 2) (range fun x : Set ι × ℕ =>
        EmbeddedCobEll.homMk (O := O) (O' := O') (τ x.1 x.2))).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, n, rfl⟩
    exact Submodule.subset_span ⟨(s, n), rfl⟩
  exact h1 (hspan X)

end ComparisonTheorems.WehrliEmbedded
