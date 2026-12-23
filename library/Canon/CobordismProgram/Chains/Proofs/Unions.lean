import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram

/-!
# Extensions to unions of subdiagrams

Maps in chosen components of the first of a chain of subdiagrams extend to their union when they
extend along each step.

## Main results

* `CobordismProgram.Chains.classesOver_comp`: components over a composite.
* `CobordismProgram.Chains.extendsOver_of_chain`: extensions to countable unions.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)
open CobordismLow

namespace CobordismProgram.Chains

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- The components over a composite are those over its steps. -/
theorem classesOver_comp {X Y W : Local.Diagram N} (α : X ⟶ Y) (β : Y ⟶ W)
    (T : Set (SSet.π₀ (mapSpace X (Local.model C)))) :
    Local.classesOver β (Local.classesOver α T) = Local.classesOver (α ≫ β) T := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Local.mk_mem_classesOver, Local.mk_mem_classesOver, Local.mk_mem_classesOver,
    Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]

/-- The first of a chain is in the union. -/
theorem le_union {F : Local.Diagram N} (s : ℕ → Local.Sub F) (n : ℕ) :
    s n ≤ Local.Sub.iUnion s :=
  fun _ _ _ hz ↦ ⟨n, hz⟩

/-- Compatible maps out of the members of a chain glue to a map out of their union. -/
theorem exists_hom_union {F A : Local.Diagram N} (s : ℕ → Local.Sub F)
    (hle : ∀ n, s n ≤ s (n + 1)) (t : ∀ n, (s n).toDiagram ⟶ A)
    (ht : ∀ n, Local.Sub.homOfLE (hle n) ≫ t (n + 1) = t n) :
    ∃ L : (Local.Sub.iUnion s).toDiagram ⟶ A,
      ∀ n, Local.Sub.homOfLE (le_union s n) ≫ L = t n := by
  have hmono : ∀ {m n}, m ≤ n → s m ≤ s n := fun h ↦ monotone_nat_of_le_succ hle h
  have hcompat : ∀ m n (hmn : m ≤ n), Local.Sub.homOfLE (hmono hmn) ≫ t n = t m := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | @step n hmn ih =>
      rw [← Local.Sub.homOfLE_comp (hmono hmn) (hle n), Category.assoc, ht n, ih]
  have hagree : ∀ {d : Local.Index N} {l : SimplexCategoryᵒᵖ} {z : (F.obj d).obj l} (m n : ℕ)
      (hm : (s m).Mem z) (hn : (s n).Mem z),
      ((t m).app d).app l ⟨z, hm⟩ = ((t n).app d).app l ⟨z, hn⟩ := by
    intro d l z m n hm hn
    rcases le_total m n with h | h
    · rw [← hcompat m n h]
      rfl
    · rw [← hcompat n m h]
      rfl
  let L : (Local.Sub.iUnion s).toDiagram ⟶ A :=
    { app := fun d ↦
        { app := fun l ↦ ↾fun z ↦ ((t z.2.choose).app d).app l ⟨z.1, z.2.choose_spec⟩
          naturality := fun l l' f ↦ by
            ext z
            refine (hagree _ z.2.choose _ ((s z.2.choose).mem_map f z.2.choose_spec)).trans ?_
            exact NatTrans.naturality_apply ((t z.2.choose).app d) f ⟨z.1, z.2.choose_spec⟩ }
      naturality := fun d d' a ↦ by
        ext l z
        refine (hagree _ z.2.choose _ ((s z.2.choose).mem_app a z.2.choose_spec)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((t z.2.choose).naturality a) l)
          ⟨z.1, z.2.choose_spec⟩ }
  refine ⟨L, fun n ↦ ?_⟩
  ext d l z
  exact hagree _ n _ z.2

/-- Maps out of a union are determined on the chain. -/
theorem union_hom_ext {F A : Local.Diagram N} (s : ℕ → Local.Sub F)
    {f g : (Local.Sub.iUnion s).toDiagram ⟶ A}
    (h : ∀ n, Local.Sub.homOfLE (le_union s n) ≫ f = Local.Sub.homOfLE (le_union s n) ≫ g) :
    f = g := by
  ext d l ⟨z, hz⟩
  obtain ⟨n, hn⟩ := hz
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h n) d) l) ⟨z, hn⟩

/-- **Extensions pass to countable unions.** -/
theorem extendsOver_of_chain {F : Local.Diagram N} (s : ℕ → Local.Sub F)
    (hle : ∀ n, s n ≤ s (n + 1)) (T : Set (SSet.π₀ (mapSpace (s 0).toDiagram (Local.model C))))
    (h : ∀ n, Local.ExtendsOver C (Local.classesOver
      (Local.Sub.homOfLE (monotone_nat_of_le_succ hle (Nat.zero_le n))) T)
      (Local.Sub.homOfLE (hle n))) :
    Local.ExtendsOver C T (Local.Sub.homOfLE
      (show s 0 ≤ Local.Sub.iUnion s from fun _ _ _ hz ↦ ⟨0, hz⟩)) := by
  intro A B i _ u v e hv
  let W := fun n ↦ {w : B ⟶ mapSpace (s n).toDiagram (Local.model C) //
    i ≫ w = u ≫ mapSpace.precomp (Local.Sub.homOfLE (le_union s n)) (Local.model C) ∧
      ∀ b, SSet.π₀.mk (w.app (op ⦋0⦌) b) ∈ Local.classesOver
        (Local.Sub.homOfLE (monotone_nat_of_le_succ hle (Nat.zero_le n))) T}
  have hstep : ∀ n, ∀ w : W n, ∃ w' : W (n + 1),
      w'.1 ≫ mapSpace.precomp (Local.Sub.homOfLE (hle n)) (Local.model C) = w.1 := fun n w ↦ by
    obtain ⟨w', h₁, h₂⟩ := h n i
      (u ≫ mapSpace.precomp (Local.Sub.homOfLE (le_union s (n + 1))) (Local.model C)) w.1 (by
        rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_comp, w.2.1]) w.2.2
    refine ⟨⟨w', h₁, fun b ↦ ?_⟩, h₂⟩
    rw [← Local.Sub.homOfLE_comp (monotone_nat_of_le_succ hle (Nat.zero_le n)) (hle n),
      ← classesOver_comp, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply, h₂]
    exact w.2.2 b
  choose next hnext using hstep
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W 0, w₀.1 = v := ⟨⟨v, e.symm, fun b ↦ Local.mk_mem_classesOver.2 (by
    rw [show Local.Sub.homOfLE (monotone_nat_of_le_succ hle (Nat.zero_le 0)) = 𝟙 (s 0).toDiagram
      from rfl, Canon.mapSpace.precomp_id]
    exact hv b)⟩, rfl⟩
  obtain ⟨w, hw, hwnext⟩ : ∃ w : ∀ n, W n, w 0 = w₀ ∧ ∀ n, w (n + 1) = next n (w n) :=
    ⟨fun n ↦ Nat.rec w₀ next n, rfl, fun _ ↦ rfl⟩
  obtain ⟨L, hL⟩ := exists_hom_union s hle (fun n ↦ Canon.mapSpace.cotensorEquiv B (w n).1)
    fun n ↦ by
      rw [← Canon.mapSpace.cotensorEquiv_precomp, hwnext n]
      exact congrArg _ (hnext n (w n))
  have hres : ∀ n, (Canon.mapSpace.cotensorEquiv B).symm L ≫
      mapSpace.precomp (Local.Sub.homOfLE (le_union s n)) (Local.model C) = (w n).1 := fun n ↦
    (Canon.mapSpace.cotensorEquiv B).injective (by
      rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply, hL n])
  refine ⟨(Canon.mapSpace.cotensorEquiv B).symm L,
    (Canon.mapSpace.cotensorEquiv A).injective (union_hom_ext s fun n ↦ ?_),
    (hres 0).trans ((congrArg Subtype.val hw).trans hw₀)⟩
  rw [← Canon.mapSpace.cotensorEquiv_precomp, ← Canon.mapSpace.cotensorEquiv_precomp,
    Category.assoc, hres n, (w n).2.1]

end CobordismProgram.Chains
