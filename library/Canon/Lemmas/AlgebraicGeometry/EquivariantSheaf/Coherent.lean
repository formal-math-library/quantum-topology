/-
Closure properties of coherent sheaves on diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Coherent sheaves are closed under kernels, cokernels and extensions

The modules on a diagram of graded rings are exact chart by chart and weight by weight.  Coherent
ones are closed under cokernels and extensions, and, if the charts are Noetherian with flat
restrictions, under kernels; so they contain the middle of an exact sequence of five terms whose
outer four terms are coherent.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.cokernel`, `IsCoherent.kernel`,
  `IsCoherent.extension`
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.of_exact`
-/

open CategoryTheory Limits ZeroObject

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The value at an open and a weight. -/
abbrev evalAt (A : X.Site) : X.Modules ⥤ ModuleCat.{0} ℂ :=
  (Linear.IsLinearCopresheaf ℂ X.Site).ι ⋙ (evaluation X.Site (ModuleCat.{0} ℂ)).obj A

instance (A : X.Site) : PreservesFiniteLimits (evalAt A) :=
  have : PreservesFiniteLimits (Linear.IsLinearCopresheaf ℂ X.Site).ι :=
    ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteLimits _ _

instance (A : X.Site) : PreservesFiniteColimits (evalAt A) :=
  have : PreservesFiniteColimits (Linear.IsLinearCopresheaf ℂ X.Site).ι :=
    ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteColimits _ _

/-- The action of the functions is additive in the functions. -/
instance additive_obj (M : X.Modules) : M.obj.Additive where
  map_add {A B f g} := by simpa using M.property (1 : ℂ) f g

/-- The value of a composite. -/
theorem map_comp_elem (M : X.Modules) {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D)
    (x : M.obj.obj A) : M.obj.map g (M.obj.map f x) = M.obj.map (f ≫ g) x := by
  rw [Functor.map_comp]
  rfl

/-- The value of a sum of functions. -/
theorem map_sum_elem (M : X.Modules) {A B : X.Site} {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ B)) (x : M.obj.obj A) :
    M.obj.map (∑ i ∈ s, f i) x = ∑ i ∈ s, M.obj.map (f i) x :=
  map_sum (AddMonoidHom.mk' (fun f => M.obj.map f x) fun f g => by
    show M.obj.map (f + g) x = _
    rw [Functor.map_add]
    rfl) f s

/-- A map of modules commutes with the action of the functions. -/
theorem app_map {M N : X.Modules} (φ : M ⟶ N) {A B : X.Site} (f : A ⟶ B) (x : M.obj.obj A) :
    φ.hom.app B (M.obj.map f x) = N.obj.map f (φ.hom.app A x) :=
  ConcreteCategory.congr_hom (φ.hom.naturality f) x

section Elements

variable {S : ShortComplex X.Modules}

theorem exists_of_exact (hS : S.Exact) (A : X.Site) (x : S.X₂.obj.obj A)
    (hx : S.g.hom.app A x = 0) : ∃ y : S.X₁.obj.obj A, S.f.hom.app A y = x :=
  ((ShortComplex.moduleCat_exact_iff _).1 (hS.map (evalAt A))) x hx

theorem app_injective {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (A : X.Site) :
    Function.Injective (φ.hom.app A) :=
  (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((evalAt A).map φ)))

theorem app_surjective {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (A : X.Site) :
    Function.Surjective (φ.hom.app A) :=
  (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((evalAt A).map φ)))

theorem app_comp_eq_zero (A : X.Site) (x : S.X₁.obj.obj A) :
    S.g.hom.app A (S.f.hom.app A x) = 0 :=
  ConcreteCategory.congr_hom
    ((((evalAt A).map_comp S.f S.g).symm.trans (congrArg (evalAt A).map S.zero)).trans
      ((evalAt A).map_zero _ _)) x

end Elements

namespace IsCoherent

/-- The zero module is coherent. -/
theorem of_isZero {M : X.Modules} (h : IsZero M) : IsCoherent M := fun U => by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun A _ =>
    ⟨fun y => ⟨fun i => i.elim0, ?_⟩, fun f => iff_of_true (by simp)
      ⟨fun j => j.elim0, fun i => i.elim0⟩⟩⟩
  have := ModuleCat.subsingleton_of_isZero ((evalAt A).map_isZero h)
  exact Subsingleton.elim (α := ((evalAt A).obj M : ModuleCat ℂ)) _ _

/-- A quotient of a coherent module by the image of a coherent one is coherent. -/
theorem cokernel {S : ShortComplex X.Modules} (hS : S.Exact) [Epi S.g] (h₁ : IsCoherent S.X₁)
    (h₂ : IsCoherent S.X₂) : IsCoherent S.X₃ := fun U => by
  obtain ⟨a, b, w, v, x, c, h₁⟩ := h₁ U
  obtain ⟨a', b', w', v', x', c', h₂⟩ := h₂ U
  choose e he using fun k => (h₂ ⟨U, w k⟩ le_rfl).1 (S.f.hom.app _ (x k))
  refine ⟨a', b' + a, w', Fin.append v' w, fun i => S.g.hom.app _ (x' i),
    fun i j => Fin.addCases (motive := fun j => (⟨U, w' i⟩ : X.Site) ⟶ ⟨U, Fin.append v' w j⟩)
      (fun j => c' i j ≫ eqToHom (by rw [Fin.append_left]))
      (fun k => e k i ≫ eqToHom (by rw [Fin.append_right])) j,
    fun A hA => ⟨fun y => ?_, fun f => ?_⟩⟩
  · obtain ⟨y', rfl⟩ := app_surjective S.g A y
    obtain ⟨f, rfl⟩ := (h₂ A hA).1 y'
    exact ⟨f, by simp only [map_sum, app_map]⟩
  have hsum : ∑ i, S.X₃.obj.map (f i) (S.g.hom.app _ (x' i)) =
      S.g.hom.app A (∑ i, S.X₂.obj.map (f i) (x' i)) := by simp only [map_sum, app_map]
  rw [hsum]
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := exists_of_exact hS A _ h0
    obtain ⟨g, rfl⟩ := (h₁ A hA).1 y
    have : ∑ i, S.X₂.obj.map (f i - ∑ k, e k i ≫ g k) (x' i) = 0 := by
      simp only [Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, map_sum_elem,
        Finset.sum_sub_distrib]
      rw [Finset.sum_comm, sub_eq_zero, ← hy]
      simp only [map_sum, app_map, ← he, map_comp_elem]
    obtain ⟨g', hg'⟩ := ((h₂ A hA).2 _).1 this
    refine ⟨fun j => Fin.addCases (motive := fun j => (⟨U, Fin.append v' w j⟩ : X.Site) ⟶ A)
      (fun j => eqToHom (by rw [Fin.append_left]) ≫ g' j)
      (fun k => eqToHom (by rw [Fin.append_right]) ≫ g k) j, fun i => ?_⟩
    rw [Fin.sum_univ_add]
    simp [← hg' i]
  · rintro ⟨g, hg⟩
    have h1 (i) : f i = (∑ j, c' i j ≫ eqToHom (by rw [Fin.append_left]) ≫ g (Fin.castAdd a j)) +
        ∑ k, e k i ≫ eqToHom (by rw [Fin.append_right]) ≫ g (Fin.natAdd b' k) := by
      rw [hg i, Fin.sum_univ_add]
      simp
    have h2 : ∑ i, S.X₂.obj.map (∑ j, c' i j ≫ eqToHom
        (by rw [Fin.append_left]) ≫ g (Fin.castAdd a j)) (x' i) = 0 :=
      ((h₂ A hA).2 _).2 ⟨_, fun i => rfl⟩
    simp only [h1, Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, Finset.sum_add_distrib]
    rw [h2, zero_add]
    simp only [map_sum_elem]
    rw [Finset.sum_comm]
    simp only [← map_comp_elem, ← map_sum, he]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← app_map S.f, ← app_map S.f, app_comp_eq_zero]

/-- An extension of coherent modules is coherent. -/
theorem extension {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsCoherent S.X₁)
    (h₃ : IsCoherent S.X₃) : IsCoherent S.X₂ := fun U => by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨a, b, w, v, x, c, h₁⟩ := h₁ U
  obtain ⟨a', b', w', v', x', c', h₃⟩ := h₃ U
  choose x'' hx'' using fun i => app_surjective S.g (⟨U, w' i⟩ : X.Site) (x' i)
  have hc' (j : Fin b') : ∑ i, S.X₃.obj.map (c' i j) (x' i) = 0 :=
    ((h₃ ⟨U, v' j⟩ le_rfl).2 _).2
      ⟨fun j' => if h : j = j' then eqToHom (by rw [h]) else 0, fun i => by
        rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm.symm]) (by simp)]
        simp⟩
  have hlift (j : Fin b') : ∃ e : ∀ k, (⟨U, w k⟩ : X.Site) ⟶ ⟨U, v' j⟩,
      ∑ i, S.X₂.obj.map (c' i j) (x'' i) = ∑ k, S.X₂.obj.map (e k) (S.f.hom.app _ (x k)) := by
    obtain ⟨y, hy⟩ := exists_of_exact hS.exact _ (∑ i, S.X₂.obj.map (c' i j) (x'' i))
      (by simp only [map_sum, app_map, hx'', hc'])
    obtain ⟨e, rfl⟩ := (h₁ _ le_rfl).1 y
    exact ⟨e, by rw [← hy]; simp only [map_sum, app_map]⟩
  choose e he using hlift
  let W : Fin (a + a') → ℤ := Fin.append w w'
  let V : Fin (b + b') → ℤ := Fin.append v v'
  let ξ : ∀ i, S.X₂.obj.obj (⟨U, W i⟩ : X.Site) :=
    Fin.addCases (fun i => S.X₂.obj.map (eqToHom (by simp [W])) (S.f.hom.app _ (x i)))
      (fun i => S.X₂.obj.map (eqToHom (by simp [W])) (x'' i))
  let M : ∀ i j, (⟨U, W i⟩ : X.Site) ⟶ ⟨U, V j⟩ := fun i j =>
    Fin.addCases (motive := fun i => (⟨U, W i⟩ : X.Site) ⟶ ⟨U, V j⟩)
      (fun i => eqToHom (by simp [W]) ≫
        Fin.addCases (motive := fun j => (⟨U, w i⟩ : X.Site) ⟶ ⟨U, V j⟩)
          (fun j => c i j ≫ eqToHom (by simp [V]))
          (fun j => -e j i ≫ eqToHom (by simp [V])) j)
      (fun i => eqToHom (by simp [W]) ≫
        Fin.addCases (motive := fun j => (⟨U, w' i⟩ : X.Site) ⟶ ⟨U, V j⟩)
          (fun _ => 0) (fun j => c' i j ≫ eqToHom (by simp [V])) j) i
  refine ⟨a + a', b + b', W, V, ξ, M, fun A hA => ⟨fun y => ?_, fun f => ?_⟩⟩
  · obtain ⟨f', hf'⟩ := (h₃ A hA).1 (S.g.hom.app A y)
    obtain ⟨y₁, hy₁⟩ := exists_of_exact hS.exact A (y - ∑ i, S.X₂.obj.map (f' i) (x'' i))
      (by rw [map_sub, map_sum, sub_eq_zero]; simp only [app_map, hx'', hf'])
    obtain ⟨f, rfl⟩ := (h₁ A hA).1 y₁
    refine ⟨Fin.addCases (fun i => eqToHom (by simp [W]) ≫ f i)
      (fun i => eqToHom (by simp [W]) ≫ f' i), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [ξ, Fin.addCases_left, Fin.addCases_right, map_comp_elem, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← app_map, ← map_sum, hy₁, sub_add_cancel]
  let f₁ (i : Fin a) : (⟨U, w i⟩ : X.Site) ⟶ A := eqToHom (by simp [W]) ≫ f (Fin.castAdd a' i)
  let f₂ (i : Fin a') : (⟨U, w' i⟩ : X.Site) ⟶ A := eqToHom (by simp [W]) ≫ f (Fin.natAdd a i)
  have hsum : ∑ i, S.X₂.obj.map (f i) (ξ i) =
      S.f.hom.app A (∑ i, S.X₁.obj.map (f₁ i) (x i)) + ∑ i, S.X₂.obj.map (f₂ i) (x'' i) := by
    rw [Fin.sum_univ_add]
    simp only [ξ, f₁, f₂, Fin.addCases_left, Fin.addCases_right, map_comp_elem, map_sum, app_map]
  have hcor (g' : ∀ j, (⟨U, v' j⟩ : X.Site) ⟶ A) :
      ∑ i, S.X₂.obj.map (∑ j, c' i j ≫ g' j) (x'' i) =
        S.f.hom.app A (∑ i, S.X₁.obj.map (∑ j, e j i ≫ g' j) (x i)) := by
    simp only [map_sum_elem, map_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← map_comp_elem, app_map, ← map_sum]
    rw [he]
  rw [hsum]
  constructor
  · intro h0
    have h3 : ∑ i, S.X₃.obj.map (f₂ i) (x' i) = 0 := by
      have := congrArg (S.g.hom.app A) h0
      rw [map_add, app_comp_eq_zero, zero_add, map_sum, map_zero] at this
      simpa only [app_map, hx''] using this
    obtain ⟨g', hg'⟩ := ((h₃ A hA).2 f₂).1 h3
    have h1 : ∑ i, S.X₁.obj.map (f₁ i + ∑ j, e j i ≫ g' j) (x i) = 0 := by
      refine app_injective S.f A ?_
      simp only [Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, Finset.sum_add_distrib,
        map_add, map_zero]
      rw [← hcor]
      simpa only [← hg'] using h0
    obtain ⟨g, hg⟩ := ((h₁ A hA).2 _).1 h1
    refine ⟨Fin.addCases (fun j => eqToHom (by simp [V]) ≫ g j)
      (fun j => eqToHom (by simp [V]) ≫ g' j), Fin.addCases (fun i => ?_) (fun i => ?_)⟩
    · rw [← cancel_epi (eqToHom (show (⟨U, w i⟩ : X.Site) = ⟨U, W (Fin.castAdd a' i)⟩ by simp [W]))]
      change f₁ i = _
      rw [Preadditive.comp_sum, Fin.sum_univ_add]
      simp only [M, Fin.addCases_left, Fin.addCases_right, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Preadditive.neg_comp, Finset.sum_neg_distrib, ← hg i]
      abel
    · rw [← cancel_epi (eqToHom (show (⟨U, w' i⟩ : X.Site) = ⟨U, W (Fin.natAdd a i)⟩ by simp [W]))]
      change f₂ i = _
      rw [Preadditive.comp_sum, Fin.sum_univ_add]
      simp [M, hg' i]
  · rintro ⟨g, hg⟩
    let g₁ (j : Fin b) : (⟨U, v j⟩ : X.Site) ⟶ A := eqToHom (by simp [V]) ≫ g (Fin.castAdd b' j)
    let g₂ (j : Fin b') : (⟨U, v' j⟩ : X.Site) ⟶ A := eqToHom (by simp [V]) ≫ g (Fin.natAdd b j)
    have h₁' (i) : f₁ i = (∑ j, c i j ≫ g₁ j) - ∑ j, e j i ≫ g₂ j := by
      simp [f₁, g₁, g₂, hg, M, Fin.sum_univ_add, Preadditive.comp_sum, sub_eq_add_neg]
    have h₂' (i) : f₂ i = ∑ j, c' i j ≫ g₂ j := by
      simp [f₂, g₂, hg, M, Fin.sum_univ_add, Preadditive.comp_sum]
    simp only [h₂', hcor, ← map_add, ← Finset.sum_add_distrib, ← LinearMap.add_apply,
      ← ModuleCat.hom_add, ← Functor.map_add, h₁', sub_add_cancel]
    rw [((h₁ A hA).2 _).2 ⟨g₁, fun i => rfl⟩, map_zero]

/-- Over Noetherian charts with flat restrictions a kernel of a map of coherent modules is
coherent. -/
theorem kernel [IsNoetherianFlat X] {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    (h₂ : IsCoherent S.X₂) (h₃ : IsCoherent S.X₃) : IsCoherent S.X₁ := fun U => by
  obtain ⟨a, b, w, v, x, c, h₂⟩ := h₂ U
  obtain ⟨a', b', u, t, y, d, h₃⟩ := h₃ U
  choose e he using fun i => (h₃ ⟨U, w i⟩ le_rfl).1 (S.g.hom.app _ (x i))
  have hg {A : X.Site} (F : ∀ i, (⟨U, w i⟩ : X.Site) ⟶ A) :
      S.g.hom.app A (∑ i, S.X₂.obj.map (F i) (x i)) =
        ∑ l, S.X₃.obj.map (∑ i, e i l ≫ F i) (y l) := by
    simp only [map_sum, app_map, map_sum_elem, ← he]
    rw [Finset.sum_comm]
    simp only [map_comp_elem]
  obtain ⟨p, s, σ, hσ, hgen⟩ := exists_syzygies (X := X) (U := U) (Sum.elim w t) u
    fun l k => match k with
      | Sum.inl i => e i l
      | Sum.inr j => d l j
  let σ' (q : Fin p) (i : Fin a) : (⟨U, w i⟩ : X.Site) ⟶ ⟨U, s q⟩ := σ q (Sum.inl i)
  have hker (q : Fin p) : S.g.hom.app _ (∑ i, S.X₂.obj.map (σ' q i) (x i)) = 0 := by
    rw [hg]
    refine ((h₃ ⟨U, s q⟩ le_rfl).2 _).2 ⟨fun j => -σ q (Sum.inr j), fun l => ?_⟩
    refine (eq_neg_of_add_eq_zero_left ((Fintype.sum_sum_type _).symm.trans (hσ q l))).trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (Preadditive.comp_neg _ _).symm
  choose k hk using fun q => exists_of_exact hS _ _ (hker q)
  obtain ⟨m, r, τ, hτ, hrel⟩ := exists_syzygies (X := X) (U := U) (Sum.elim s v) w
    fun i z => match z with
      | Sum.inl q => σ' q i
      | Sum.inr j => c i j
  let τ' (q : Fin p) (n : Fin m) : (⟨U, s q⟩ : X.Site) ⟶ ⟨U, r n⟩ := τ n (Sum.inl q)
  let τ'' (j : Fin b) (n : Fin m) : (⟨U, v j⟩ : X.Site) ⟶ ⟨U, r n⟩ := τ n (Sum.inr j)
  refine ⟨p, m, s, r, k, τ', fun A hA => ?_⟩
  have hval (G : ∀ q, (⟨U, s q⟩ : X.Site) ⟶ A) :
      S.f.hom.app A (∑ q, S.X₁.obj.map (G q) (k q)) =
        ∑ i, S.X₂.obj.map (∑ q, σ' q i ≫ G q) (x i) := by
    simp only [map_sum, app_map, hk, map_comp_elem, map_sum_elem]
    exact Finset.sum_comm
  refine ⟨fun z => ?_, fun G => ?_⟩
  · obtain ⟨F, hF⟩ := (h₂ A hA).1 (S.f.hom.app A z)
    obtain ⟨h, hh⟩ := ((h₃ A hA).2 fun l => ∑ i, e i l ≫ F i).1
      (by rw [← hg, hF, app_comp_eq_zero])
    obtain ⟨g, hgq⟩ := hgen A hA (fun k => match k with
      | Sum.inl i => F i
      | Sum.inr j => -h j) fun l => by
        simp [Fintype.sum_sum_type, hh l]
    refine ⟨g, app_injective S.f A ?_⟩
    rw [hval, ← hF]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun F => S.X₂.obj.map F (x i)) (hgq (Sum.inl i)).symm
  · rw [← (app_injective S.f A).eq_iff, map_zero, hval, (h₂ A hA).2]
    constructor
    · rintro ⟨h, hh⟩
      obtain ⟨g, hgq⟩ := hrel A hA (fun z => match z with
        | Sum.inl q => G q
        | Sum.inr j => -h j) fun i => by
          simp [Fintype.sum_sum_type, hh i]
      exact ⟨g, fun q => hgq (Sum.inl q)⟩
    · rintro ⟨g, hgG⟩
      refine ⟨fun j => -∑ n, τ'' j n ≫ g n, fun i => ?_⟩
      simp only [hgG, Preadditive.comp_sum, Preadditive.comp_neg, Finset.sum_neg_distrib]
      rw [eq_neg_iff_add_eq_zero, Finset.sum_comm]
      refine Eq.trans (congrArg (_ + ·) Finset.sum_comm) ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp only [← Category.assoc, ← Preadditive.sum_comp, ← Preadditive.add_comp]
      rw [show ∑ q, σ' q i ≫ τ' q n + ∑ j, c i j ≫ τ'' j n = 0 from
        (Fintype.sum_sum_type _).symm.trans (hτ n i), zero_comp]

/-- Coherence is invariant under isomorphisms. -/
theorem of_iso {M N : X.Modules} (e : M ≅ N) (h : IsCoherent M) : IsCoherent N :=
  cokernel (S := ShortComplex.mk (0 : (0 : X.Modules) ⟶ M) e.hom zero_comp)
    ((ShortComplex.exact_iff_mono _ rfl).2 (inferInstanceAs (Mono e.hom)))
    (of_isZero (isZero_zero _)) h

/-- The middle of an exact sequence of five terms is coherent if the other four are. -/
theorem of_exact [IsNoetherianFlat X] {M₁ M₂ M₃ M₄ M₅ : X.Modules} (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃)
    (f₃ : M₃ ⟶ M₄) (f₄ : M₄ ⟶ M₅) {w₂ : f₁ ≫ f₂ = 0} {w₃ : f₂ ≫ f₃ = 0} {w₄ : f₃ ≫ f₄ = 0}
    (e₂ : (ShortComplex.mk f₁ f₂ w₂).Exact) (e₃ : (ShortComplex.mk f₂ f₃ w₃).Exact)
    (e₄ : (ShortComplex.mk f₃ f₄ w₄).Exact) (h₁ : IsCoherent M₁) (h₂ : IsCoherent M₂)
    (h₄ : IsCoherent M₄) (h₅ : IsCoherent M₅) : IsCoherent M₃ := by
  let C := Limits.cokernel f₁
  let K := Limits.kernel f₄
  have hC : IsCoherent C :=
    cokernel (S := ShortComplex.mk f₁ (cokernel.π f₁) (cokernel.condition f₁))
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f₁)) h₁ h₂
  have hK : IsCoherent K :=
    kernel (S := ShortComplex.mk (kernel.ι f₄) f₄ (kernel.condition f₄))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f₄)) h₄ h₅
  let S' : ShortComplex X.Modules :=
    ShortComplex.mk (cokernel.desc f₁ f₂ w₂) (kernel.lift f₄ f₃ w₄)
      (by rw [← cancel_epi (cokernel.π f₁), ← cancel_mono (kernel.ι f₄)]; simp [w₃])
  have hm : Mono S'.f := e₂.mono_cokernelDesc
  have he : Epi S'.g := e₄.epi_kernelLift
  refine extension (S := S') ?_ hC hK
  let S'' : ShortComplex X.Modules :=
    ShortComplex.mk f₂ (kernel.lift f₄ f₃ w₄) (by rw [← cancel_mono (kernel.ι f₄)]; simp [w₃])
  have hex : S''.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι f₄ } : S'' ⟶ ShortComplex.mk f₂ f₃ w₃)).2 e₃
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := cokernel.π f₁, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } : S'' ⟶ S')).1 hex) hm he

end IsCoherent

end AlgebraicGeometry.GradedRingDiagram
