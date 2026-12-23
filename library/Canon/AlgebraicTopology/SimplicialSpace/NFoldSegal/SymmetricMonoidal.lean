import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal
import Canon.AlgebraicTopology.Spectrum.GammaSpace

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

noncomputable section

def SimplexCategory.edgePullback {a b : ℕ} (g : Fin (a + 1) →o Fin (b + 1))
    (x : Option (Fin b)) : Option (Fin a) :=
  x.bind fun j => if h : ∃ k : Fin a, g k.castSucc ≤ j.castSucc ∧ j.castSucc < g k.succ
    then some (Fin.find _ h) else none

namespace FinBasedSet

def segalMorphism (m : ℕ) (β : Fin m) : plus m ⟶ plus 1 :=
  ObjectProperty.homMk ⟨fun j => if j = some β then some 0 else none,
    if_neg (by simp only [reduceCtorEq, not_false_eq_true])⟩

def ofSimplexOp : SimplexCategoryᵒᵖ ⥤ FinBasedSet where
  obj m := plus m.unop.len
  map φ := ObjectProperty.homMk ⟨edgePullback φ.unop.toOrderHom, rfl⟩
  map_id m := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    change edgePullback (Hom.toOrderHom (𝟙 m.unop)) x = x
    rcases x with _ | j
    · rfl
    · simp only [edgePullback, Option.bind_some, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
        id_eq]
      rw [dif_pos ⟨j, le_rfl, Fin.castSucc_lt_succ⟩, Option.some_inj, Fin.find_eq_iff]
      exact ⟨⟨le_rfl, Fin.castSucc_lt_succ⟩, fun i hi h => absurd (h.2.trans_le
        (Fin.castSucc_lt_iff_succ_le.1 hi)) (lt_irrefl _)⟩))
  map_comp {m₁ m₂ m₃} φ ψ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    change edgePullback (Hom.toOrderHom (ψ.unop ≫ φ.unop)) x =
      edgePullback ψ.unop.toOrderHom (edgePullback φ.unop.toOrderHom x)
    have key : ∀ {a b : ℕ} (g : Fin (a + 1) →o Fin (b + 1)) (j : Fin b) (k : Fin a),
        edgePullback g (some j) = some k ↔ g k.castSucc ≤ j.castSucc ∧ j.castSucc < g k.succ := by
      intro a b g j k
      simp only [edgePullback, Option.bind_some]
      split_ifs with h
      · rw [Option.some_inj, Fin.find_eq_iff]
        refine ⟨fun h' => h'.1, fun hk => ⟨hk, fun i hi hi' => absurd (hi'.2.trans_le
          ((g.monotone (Fin.castSucc_lt_iff_succ_le.1 hi)).trans hk.1)) (lt_irrefl _)⟩⟩
      · simp only [false_iff]
        exact fun hk => h ⟨k, hk⟩
    rcases x with _ | j
    · rfl
    set g := φ.unop.toOrderHom
    set h := ψ.unop.toOrderHom
    rw [SimplexCategory.comp_toOrderHom]
    ext i
    rw [key]
    simp only [OrderHom.comp_coe, Function.comp_apply]
    rcases hy : edgePullback g (some j) with _ | k
    · simp only [edgePullback, Option.bind_none, reduceCtorEq, iff_false]
      rintro ⟨h1, h2⟩
      have hS : ∃ w, j.castSucc < g w := ⟨_, h2⟩
      obtain ⟨k, hk⟩ : ∃ k, Fin.succ k = Fin.find _ hS := by
        refine Fin.exists_succ_eq.2 fun h0 => ?_
        have h3 := Fin.find_spec hS
        rw [h0] at h3
        exact absurd (h3.trans_le ((g.monotone (Fin.zero_le _)).trans h1)) (lt_irrefl _)
      have h4 : g k.castSucc ≤ j.castSucc := not_lt.1 (Fin.find_min hS (by
        rw [← hk]; exact Fin.castSucc_lt_succ))
      have h5 : j.castSucc < g k.succ := by rw [hk]; exact Fin.find_spec hS
      rw [(key g j k).2 ⟨h4, h5⟩] at hy
      exact absurd hy (by simp only [reduceCtorEq, not_false_eq_true])
    · have hk := (key g j k).1 hy
      rw [key]
      refine ⟨fun ⟨h1, h2⟩ => ⟨not_lt.1 fun hlt => ?_, lt_of_not_ge fun hle => ?_⟩,
        fun ⟨h3, h4⟩ => ⟨(g.monotone h3).trans hk.1,
          hk.2.trans_le (g.monotone (Fin.castSucc_lt_iff_succ_le.1 h4))⟩⟩
      · exact absurd (hk.2.trans_le ((g.monotone (Fin.castSucc_lt_iff_succ_le.1 hlt)).trans h1))
          (lt_irrefl _)
      · exact absurd (h2.trans_le ((g.monotone hle).trans hk.1)) (lt_irrefl _)))

end FinBasedSet

namespace CategoryTheory.NFoldSimplicialObject

open FinBasedSet

variable {n : ℕ}

def monoidalUnit (A : FinBasedSet ⥤ NFoldSimplicialObject n DeltaGenerated.{u}) :
    A.obj (plus 0) ⟶ A.obj (plus 1) :=
  A.map (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

structure SymmetricMonoidalStructure (X : NFoldSimplicialObject n DeltaGenerated.{u}) where
  delooping : (i : ℕ) → NFoldSimplicialObject (n + i + 1) DeltaGenerated.{u}
  basepoint : (i : ℕ) → (delooping i).obj fun _ => op ⦋0⦌
  isMonoidal : ∀ i, IsMonoidalHybridDelooping i (delooping i) (basepoint i)
  loopingIso : (levelwiseWeakEquivalences n).Q.obj X ≅
    (levelwiseWeakEquivalences n).Q.obj (looping (delooping 0) (basepoint 0))
  loopingIsoSucc : ∀ i : ℕ, (levelwiseWeakEquivalences (n + i + 1)).Q.obj (delooping i) ≅
    (levelwiseWeakEquivalences (n + i + 1)).Q.obj (looping (delooping (i + 1)) (basepoint (i + 1)))

end CategoryTheory.NFoldSimplicialObject
