import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPushouts

/-!
# Squares of universal edges are pushouts on algebras of components

Let `s : X ⟶ V` be a map of prestacks, `d` an edge from a point of `V` to the image of a point of
`X`, universal among such edges, and `e` another such edge, determining the edges out of its point
of `X`. When `e` followed by the image of an edge `a` is an edge `c` followed by `d`, the algebras
of components form a pushout square: a pair of maps to a discrete algebra is realised by points
over it and edges to these.

## Main results

* `DerivedGeometry.SupportConditions.isPushout_of_universal_square`.
* `DerivedGeometry.SupportConditions.surjective_of_isPushout`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.Prestack (Sends discreteComponents)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k]

/-- In a pushout of algebras along a surjection the other side is surjective. -/
theorem surjective_of_isPushout {A B C D : CommAlgCat.{u} k} {i : A ⟶ B} {j : A ⟶ C} {i' : B ⟶ D}
    {j' : C ⟶ D} (h : IsPushout i j i' j') (hi : Function.Surjective i.hom) :
    Function.Surjective j'.hom := by
  let E : CommAlgCat.{u} k := CommAlgCat.of k j'.hom.range
  let r : C ⟶ E := CommAlgCat.ofHom j'.hom.rangeRestrict
  let m : E ⟶ D := CommAlgCat.ofHom j'.hom.range.val
  have hle : ∀ b, i'.hom b ∈ j'.hom.range := fun b => by
    obtain ⟨a, rfl⟩ := hi b
    exact ⟨j.hom a, (congrArg (fun f : A ⟶ D => f.hom a) h.w).symm⟩
  let l : B ⟶ E := CommAlgCat.ofHom (i'.hom.codRestrict j'.hom.range hle)
  have hl : i ≫ l = j ≫ r := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    Subtype.ext (congrArg (fun f : A ⟶ D => f.hom a) h.w))
  have hm : h.desc l r hl ≫ m = 𝟙 D := h.hom_ext
    (by rw [h.inl_desc_assoc, Category.comp_id]; rfl)
    (by rw [h.inr_desc_assoc, Category.comp_id]; rfl)
  intro x
  obtain ⟨c, hc⟩ := ((h.desc l r hl).hom x).2
  exact ⟨c, hc.trans (congrArg (fun f : D ⟶ D => f.hom x) hm)⟩

variable {X V : Prestack k} [Quasicategory X.points] [Quasicategory V.points] (s : X ⟶ V)
  {v v' : V.points _⦋0⦌} {x x' : X.points _⦋0⦌}
  (e : Edge v ((Prestack.Hom.points s).app (op ⦋0⦌) x))
  (d : Edge v' ((Prestack.Hom.points s).app (op ⦋0⦌) x')) (c : Edge v v') (a : Edge x x')

/-- **Squares of universal edges are pushouts.** -/
theorem isPushout_of_universal_square
    (hex : ∀ (y : X.points _⦋0⦌) (δ : Edge v' ((Prestack.Hom.points s).app (op ⦋0⦌) y)),
      ∃ g : Edge x' y, homMk d.toTruncated ≫ homMk (g.map (Prestack.Hom.points s)).toTruncated =
        homMk δ.toTruncated)
    (huniq' : ∀ (y : X.points _⦋0⦌) (g g' : Edge x' y),
      homMk d.toTruncated ≫ homMk (g.map (Prestack.Hom.points s)).toTruncated =
        homMk d.toTruncated ≫ homMk (g'.map (Prestack.Hom.points s)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    (huniq : ∀ (y : X.points _⦋0⦌) (g g' : Edge x y),
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points s)).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points s)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    (sq : homMk e.toTruncated ≫ homMk (a.map (Prestack.Hom.points s)).toTruncated =
      homMk c.toTruncated ≫ homMk d.toTruncated)
    {A B C D : CommAlgCat.{u} k} {i : A ⟶ B} {j : A ⟶ C} {i' : B ⟶ D} {j' : C ⟶ D}
    (he : Sends e i) (hc : Sends c j) (ha : Sends a i') (hd : Sends d j') :
    IsPushout i j i' j' := by
  let S := Prestack.Hom.points s
  let M := SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map S)
  have hM : ∀ {x y z : X.points _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z},
      homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated →
        homMk (a.map S).toTruncated ≫ homMk (b.map S).toTruncated =
          homMk (c.map S).toTruncated :=
    fun h => (M.map_comp _ _).symm.trans (congrArg M.map h)
  have hpush : ∀ {y : X.points _⦋0⦌} {R : CommAlgCat.{u} k},
      X.proj.app (op ⦋0⦌) y = discreteVertex R →
        V.proj.app (op ⦋0⦌) (S.app (op ⦋0⦌) y) = discreteVertex R := fun hy =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj s) (op ⦋0⦌))
      _).trans hy
  have w : i ≫ i' = j ≫ j' := by
    obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq
      (homMk e.toTruncated ≫ homMk (a.map S).toTruncated)
    exact (he.comp (ha.map s) hm.symm).unique (hc.comp hd (sq.symm.trans hm.symm))
  have exs : ∀ {R : CommAlgCat.{u} k} (α : B ⟶ discreteComponents R)
      (β : C ⟶ discreteComponents R), i ≫ α = j ≫ β → ∃ ψ, i' ≫ ψ = α ∧ j' ≫ ψ = β := by
    intro R α β h
    obtain ⟨y, hy, g, hg⟩ := Prestack.exists_edge_sends ha.source α
    obtain ⟨z, hz, δ, hδ⟩ := Prestack.exists_edge_sends hd.source β
    obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq (homMk c.toTruncated ≫ homMk δ.toTruncated)
    obtain ⟨c₂, hc₂⟩ := TwoCells.exists_homMk_eq
      (homMk e.toTruncated ≫ homMk (g.map S).toTruncated)
    have s₁ : Sends c₁ (j ≫ β) := hc.comp hδ hc₁.symm
    have s₂ : Sends c₂ (j ≫ β) := h ▸ he.comp (hg.map s) hc₂.symm
    obtain ⟨u, hu, huc⟩ := Prestack.exists_vertical_comp hz (hpush hy) c₁ c₂ s₁ s₂
    obtain ⟨δ', hδ'⟩ := TwoCells.exists_homMk_eq (homMk δ.toTruncated ≫ homMk u.toTruncated)
    have sδ' : Sends δ' β := by
      have := hδ.comp (Prestack.sends_id_of_vertical hz hu) hδ'.symm
      rwa [Category.comp_id] at this
    obtain ⟨G, hG⟩ := hex y δ'
    obtain ⟨g₁, hg₁⟩ := TwoCells.exists_homMk_eq (homMk a.toTruncated ≫ homMk G.toTruncated)
    have hgg : homMk g₁.toTruncated = homMk g.toTruncated := huniq y g₁ g
      ((congrArg (_ ≫ ·) (hM hg₁.symm).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) sq).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hG.trans hδ')).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hc₁.symm).trans (huc.trans hc₂))))))))
    obtain ⟨ψ, hψ⟩ := Prestack.exists_sends G ha.target (Prestack.piZero_of_discreteVertex hy)
    obtain ⟨δ₁, hδ₁⟩ := TwoCells.exists_homMk_eq
      (homMk d.toTruncated ≫ homMk (G.map S).toTruncated)
    exact ⟨ψ, ((ha.comp hψ hg₁.symm).of_homMk_eq hgg).unique hg,
      ((hd.comp (hψ.map s) hδ₁.symm).of_homMk_eq (hδ₁.trans hG)).unique sδ'⟩
  have unq : ∀ {R : CommAlgCat.{u} k} (ψ₁ ψ₂ : D ⟶ discreteComponents R),
      i' ≫ ψ₁ = i' ≫ ψ₂ → j' ≫ ψ₁ = j' ≫ ψ₂ → ψ₁ = ψ₂ := by
    intro R ψ₁ ψ₂ h h'
    obtain ⟨y₁, hy₁, G₁, hG₁⟩ := Prestack.exists_edge_sends ha.target ψ₁
    obtain ⟨y, hy, G', hG'⟩ := Prestack.exists_edge_sends ha.target ψ₂
    obtain ⟨g₁, hg₁⟩ := TwoCells.exists_homMk_eq (homMk a.toTruncated ≫ homMk G₁.toTruncated)
    obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq (homMk a.toTruncated ≫ homMk G'.toTruncated)
    obtain ⟨u, hu, hgu⟩ := Prestack.exists_vertical_comp hy₁ hy g₁ g'
      (h ▸ ha.comp hG₁ hg₁.symm) (ha.comp hG' hg'.symm)
    obtain ⟨G, hGu⟩ := TwoCells.exists_homMk_eq (homMk G₁.toTruncated ≫ homMk u.toTruncated)
    have hG : Sends G ψ₁ := by
      have := hG₁.comp (Prestack.sends_id_of_vertical hy₁ hu) hGu.symm
      rwa [Category.comp_id] at this
    have hb : homMk a.toTruncated ≫ homMk G.toTruncated = homMk g'.toTruncated :=
      (congrArg (_ ≫ ·) hGu).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hg₁.symm).trans hgu))
    obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq
      (homMk d.toTruncated ≫ homMk (G.map S).toTruncated)
    obtain ⟨t', ht'⟩ := TwoCells.exists_homMk_eq
      (homMk d.toTruncated ≫ homMk (G'.map S).toTruncated)
    have htt : homMk t.toTruncated = homMk t'.toTruncated := by
      refine Prestack.homMk_eq_of_comp_eq (hpush hy) c t t' (hd.comp (hG.map s) ht.symm)
        (h' ▸ hd.comp (hG'.map s) ht'.symm) ?_
      exact (congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) sq.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((hM hb).trans (hM hg'.symm).symm)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht'.symm))))))))
    exact hG.unique (hG'.of_homMk_eq (huniq' y G G' (ht.symm.trans (htt.trans ht'))).symm)
  have desc : ∀ p : PushoutCocone i j, ∃ ψ : D ⟶ p.pt, i' ≫ ψ = p.inl ∧ j' ≫ ψ = p.inr := by
    intro p
    obtain ⟨ψ, h₁, h₂⟩ := exs (p.inl ≫ (discreteRingIso p.pt).inv)
      (p.inr ≫ (discreteRingIso p.pt).inv)
      (by rw [← Category.assoc, p.condition, Category.assoc])
    exact ⟨ψ ≫ (discreteRingIso p.pt).hom,
      by rw [← Category.assoc, h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id],
      by rw [← Category.assoc, h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  choose ψ hψ₁ hψ₂ using desc
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ ψ hψ₁ hψ₂ fun p m h₁ h₂ => ?_⟩⟩
  refine (cancel_mono (discreteRingIso p.pt).inv).1 (unq _ _ ?_ ?_)
  · rw [← Category.assoc, ← Category.assoc, h₁, hψ₁]
  · rw [← Category.assoc, ← Category.assoc, h₂, hψ₂]

end DerivedGeometry.SupportConditions
