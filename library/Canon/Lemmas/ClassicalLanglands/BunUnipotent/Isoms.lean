/-
Representability of the arrows of a double coset groupoid along an extension by vector functors.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Solution

/-!
# Arrows are represented by algebras of finite presentation

Along an extension of cospans by vector functors the arrows over a given arrow of the quotient are
cut out by the finitely many cokernel coordinates of the obstruction and are then a torsor under
the kernel of the layer.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k}

/-- A cospan of trivial groups has representable arrows. -/
theorem hasIsoms_of_subsingleton [∀ A, Subsingleton (d.L.obj A)] [∀ A, Subsingleton (d.R.obj A)]
    [∀ A, Subsingleton (d.M.obj A)] : d.HasIsoms := fun A g g' ↦
  ⟨A, 𝟙 A, (1, 1), RingHom.FinitePresentation.id A, Subsingleton.elim _ _, fun C i q _ ↦
    ⟨i, ⟨Category.id_comp i, Subsingleton.elim _ _⟩, fun h hh ↦ by simpa using hh.1⟩⟩

namespace Extension

variable {d' : Cospan k} {VL VR V : Type u} [AddCommGroup VL] [Module k VL] [AddCommGroup VR]
  [Module k VR] [AddCommGroup V] [Module k V] (E : d.Extension d' VL VR V) {n h : ℕ}

/-- Arrows are represented by algebras of finite presentation if they are so in the quotient and
the layer has finite-dimensional kernel and cokernel. -/
theorem hasIsoms (S : LinearSolver E.difference n h) (H : d'.HasIsoms) : d.HasIsoms := by
  intro A g g'
  obtain ⟨B₁, j₁, p', hj₁, hp', huniv⟩ := H A (E.extM.proj.app A g) (E.extM.proj.app A g')
  obtain ⟨l, hl⟩ := E.extL.proj_surjective B₁ p'.1
  obtain ⟨r, hr⟩ := E.extR.proj_surjective B₁ p'.2
  obtain ⟨c, hc⟩ := E.exists_obstruction (m := d.M.map j₁ g) (m' := d.M.map j₁ g') (l := l)
    (r := r) (by rw [app_map, app_map, hl, hr]; exact hp')
  obtain ⟨B₂, q₂, hq₂, hzero, hvan⟩ := exists_vanishing B₁ (fun i ↦ coord (S.cokerCoord i) c)
  obtain ⟨B₃, q₃, y, u, -, hq₃, hu, hsol⟩ := S.exists_universal_solution B₂
    (-tensorMap V q₂ c) (fun i ↦ by rw [map_neg, coord_tensorMap, hzero, neg_zero])
  have key {C : CommAlgCat.{u} k} (f : B₁ ⟶ C) (w : C ⊗[k] (VL × VR)) :
      d.Carries (d.M.map (j₁ ≫ f) g) (d.M.map (j₁ ≫ f) g')
        (E.lift (d.L.map f l) (d.R.map f r) w) ↔
      E.difference.lTensor C w = -tensorMap V f c := by
    refine E.equation_iff ?_ w
    rw [app_map, app_map, ← map_map, ← map_map, ← map_mul, ← E.extM.map_incl, ← map_mul,
      ← map_mul, hc]
  refine ⟨B₃, j₁ ≫ q₂ ≫ q₃, E.lift (d.L.map (q₂ ≫ q₃) l) (d.R.map (q₂ ≫ q₃) r) u,
    hq₃.comp (hq₂.comp hj₁), (key _ u).mpr (by rw [hu, map_neg, tensorMap_comp]),
    fun C i q hq ↦ ?_⟩
  have hq' := E.carries_proj hq
  rw [app_map, app_map] at hq'
  obtain ⟨h₁, ⟨hj, hproj⟩, h₁uniq⟩ := huniv C i _ hq'
  obtain ⟨w, rfl⟩ := E.exists_lift (l := d.L.map h₁ l) (r := d.R.map h₁ r) (q := q)
    (by rw [app_map, hl]; exact (congrArg Prod.fst hproj).symm)
    (by rw [app_map, hr]; exact (congrArg Prod.snd hproj).symm)
  have hw := (key h₁ w).mp (hj.symm ▸ hq)
  have hzero' : ∀ t, h₁ (coord (S.cokerCoord t) c) = 0 := fun t ↦ by
    rw [← coord_tensorMap]
    have := congrArg (coord (S.cokerCoord t)) hw
    rw [S.coord_map, map_neg, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨h₂, hq₂h₂, h₂uniq⟩ := hvan C h₁ hzero'
  obtain ⟨h₃, ⟨hq₃h₃, hh₃u⟩, h₃uniq⟩ := hsol C h₂ w
    (by rw [hw, map_neg, ← tensorMap_comp, hq₂h₂])
  have hcomp : (q₂ ≫ q₃) ≫ h₃ = h₁ := by rw [Category.assoc, hq₃h₃, hq₂h₂]
  refine ⟨h₃, ⟨by simpa [Category.assoc] using (congrArg (j₁ ≫ ·) hcomp).trans hj,
    by rw [E.mapArrow_lift, hh₃u, map_map, map_map, hcomp]⟩, fun e he ↦ ?_⟩
  have he' := he.2
  rw [E.mapArrow_lift, map_map, map_map] at he'
  have e₁ : (q₂ ≫ q₃) ≫ e = h₁ := by
    refine h₁uniq _ ⟨by simpa [Category.assoc] using he.1, ?_⟩
    refine Prod.ext ?_ ?_
    · have := congrArg (fun q ↦ E.extL.proj.app C q.1) he'
      simp only [mapArrow, ← hl, ← app_map]
      simpa [lift, VectorExtension.proj_incl, app_map] using this
    · have := congrArg (fun q ↦ E.extR.proj.app C q.2) he'
      simp only [mapArrow, ← hr, ← app_map]
      simpa [lift, VectorExtension.proj_incl, app_map] using this
  rw [e₁] at he'
  exact h₃uniq e ⟨h₂uniq _ (by rw [← e₁, Category.assoc]), E.lift_injective _ _ he'⟩

end Extension

end BunUnipotent.Cospan
