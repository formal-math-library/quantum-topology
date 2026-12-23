/-
Decorated duals of oriented complexes under increasing renamings.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.DefectTQFT.Orbifold.DualSplit

/-!
# Renamed duals of oriented complexes

Signs that give the values of a function on orderings are carried, by a renaming that increases
on each face and keeps these values, to signs that give the renamed values. So the decorated dual
of the renamed complex is the renamed decorated dual.

* `DefectTQFT.natSign_image_eq`: the signs of a renamed top simplex.
* `DefectTQFT.OrbifoldLabels.natDual_rename_natSign`: the duals.
-/

noncomputable section

open Finset Function Pachner

namespace DefectTQFT

universe u

/-- A renaming increasing on the members of a list keeps the sign of the listing, if it keeps the
sign of the set. -/
theorem natSign_map {σ σ' : Finset ℕ → ℤˣ} {g : ℕ → ℕ} {l : List ℕ}
    (hg : StrictMonoOn g {a | a ∈ l}) (h : σ' (l.toFinset.image g) = σ l.toFinset) :
    natSign σ' (l.map g) = natSign σ l := by
  have e : (l.map g).toFinset = l.toFinset.image g := by
    ext
    simp
  rw [natSign, natSign, e, h, inversions_map hg]

/-- The signs of a top simplex and of its image under an increasing renaming that keeps the values
are the same. -/
theorem natSign_image_eq {d : ℕ} {K L : Set (Finset ℕ)} {σ σ' : Finset ℕ → ℤˣ}
    {ω ω' : (Fin (d + 1) → ℕ) → ℤ} {f : ℕ → ℕ}
    (hσ : ∀ g, Injective g → univ.image g ∈ K → ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g)
    (hσ' : ∀ g, Injective g → univ.image g ∈ L → ((natSign σ' (List.ofFn g) : ℤˣ) : ℤ) = ω' g)
    (hval : ∀ g, Injective g → univ.image g ∈ K → ω' (f ∘ g) = ω g)
    {t : Finset ℕ} (ht : t ∈ K) (htL : t.image f ∈ L) (hmono : StrictMonoOn f (t : Set ℕ))
    (hcard : t.card = d + 1) : σ' (t.image f) = σ t := by
  set e : Fin (d + 1) → ℕ := ⇑(t.orderEmbOfFin hcard)
  have he : univ.image e = t := image_orderEmbOfFin_univ t hcard
  have hmem : ∀ i, e i ∈ (t : Set ℕ) := orderEmbOfFin_mem t hcard
  have hfe : Injective (f ∘ e) := fun a b hab =>
    (t.orderEmbOfFin hcard).injective (hmono.injOn (hmem a) (hmem b) hab)
  have h₁ := hσ e (t.orderEmbOfFin hcard).injective (he.symm ▸ ht)
  have h₂ := hσ' (f ∘ e) hfe (by rw [← image_image, he]; exact htL)
  rw [hval e (t.orderEmbOfFin hcard).injective (he.symm ▸ ht), ← h₁, Units.val_inj,
    ← List.map_ofFn, natSign, natSign,
    show ((List.ofFn e).map f).toFinset = t.image f by
      rw [List.map_ofFn, toFinset_ofFn, ← image_image, he],
    inversions_map (hmono.mono fun a ha => ?_), toFinset_ofFn, he, mul_left_inj] at h₂
  · exact h₂
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact hmem i

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c : ℕ}

/-- A renaming, injective on the vertices and increasing on each face, that keeps the signs of
the top simplices carries the dual to the dual. -/
theorem natDual_rename_natSign {K : Set (Finset ℕ)} (hK : IsFiniteComplex K) {f : ℕ → ℕ}
    (hf : Set.InjOn f (vertexSet K)) (hmono : ∀ t ∈ K, StrictMonoOn f (t : Set ℕ))
    {σ σ' : Finset ℕ → ℤˣ} (h : ∀ t ∈ K, t.card + c = n + 1 → σ' (t.image f) = σ t) :
    Set.InjOn (barycentreMap f) (A.natDual c K hK (natSign σ)).vertices ∧
      A.natDual c (rename f K) (hK.rename f) (natSign σ') =
        (A.natDual c K hK (natSign σ)).map (barycentreMap f) := by
  classical
  set g := Function.invFunOn f (vertexSet K)
  have hgf : ∀ x ∈ vertexSet K, g (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
  obtain ⟨hinj, heq⟩ := A.natDual_rename hK hf hmono (c := c)
    (o := natSign σ) (o' := fun l => natSign σ (l.map g)) fun l hl => by
      rw [List.map_map]
      exact congrArg (natSign σ) ((List.map_congr_left fun x hx => hgf x (hl x hx)).trans l.map_id)
  refine ⟨hinj, .trans ?_ heq⟩
  refine A.natDual_congr (hK.rename f) fun l hnd hl hlen => ?_
  obtain ⟨t, ht, e⟩ := hl
  replace e : t.image f = l.toFinset := e
  have htv := hK.subset_vertexSet ht
  have hcard : t.card = l.length := by
    rw [← card_image_of_injOn (hf.mono htv), e, List.card_toFinset,
      List.dedup_eq_self.2 hnd]
  have hback : (l.toFinset).image g = t := by
    rw [← e, image_image]
    exact (image_congr fun x hx => hgf x (htv hx)).trans image_id'
  refine (natSign_map (fun a ha b hb hab => ?_) ?_).symm
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 (e.symm ▸ List.mem_toFinset.2 ha : a ∈ t.image f)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (e.symm ▸ List.mem_toFinset.2 hb : b ∈ t.image f)
    rw [hgf x (htv hx), hgf y (htv hy)]
    exact ((hmono t ht).lt_iff_lt hx hy).1 hab
  · rw [hback, ← e, h t ht (by omega)]

end OrbifoldLabels

end DefectTQFT

end
