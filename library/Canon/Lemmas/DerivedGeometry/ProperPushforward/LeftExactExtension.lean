import Canon.Lemmas.DerivedGeometry.ProperPushforward.TruncationApproximation

/-!
# Functors that are fully faithful towards bounded below objects

A t-exact functor that is an equivalence on the objects bounded below by each bound is bijective on
maps from any object to a bounded below one.  For two such functors `Ψ`, `Ψ'` let `F` lie over a
functor `G` with a left adjoint `L`.  If the maps from `b` into `F x` come from small objects, and
`L (Ψ' b)` is approximated by images of small objects, then `Ψ'` is bijective on maps from `b` to
`F x`.

For `F` the pushforward of ind-coherent sheaves this shows that it is left t-exact
(Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, Proposition 2.1.2).

## Main results

* `ProperPushforward.bijective_map_of_plus`: maps to bounded below objects.
* `ProperPushforward.bijective_map_obj`: maps to values of `F`.
-/

namespace ProperPushforward

open CategoryTheory Filter Limits Pretriangulated Triangulated

section Plus

variable {B C : Type*} [Category* B] [Category* C] [Preadditive B] [Preadditive C]
  [HasZeroObject B] [HasZeroObject C] [HasShift B ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated B] [Pretriangulated C] (t : TStructure B) (t' : TStructure C)
  (F : B ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- A right t-exact functor that is bijective on maps between objects with a common lower bound is
bijective on maps from any object to a bounded below one. -/
theorem bijective_map_of_plus (hle : ∀ (X : B) (n : ℤ), t.le n X → t'.le n (F.obj X))
    (hge : ∀ (X : B) (n : ℤ), t.ge n X → t'.ge n (F.obj X))
    (h : ∀ (n : ℤ) (X Y : B), t.ge n X → t.ge n Y → Function.Bijective (F.map : (X ⟶ Y) → _))
    (X : B) {Y : B} (hY : t.plus Y) : Function.Bijective (F.map : (X ⟶ Y) → _) := by
  obtain ⟨m, hm⟩ := id hY
  obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := (((eventually_bijective_truncGEπ_comp t X Y hY).and
    (eventually_bijective_map_truncGEπ_comp t t' F 0 (fun X n hX => by simpa using hle X n hX) X
      (F.obj Y) ⟨m, ⟨hge Y m hm.ge⟩⟩)).and (eventually_le_atBot m)).exists
  have h₃ := h n ((t.truncGE n).obj X) Y (t.ge_of_isGE _ n) (t.ge_antitone hn _ hm.ge)
  have e : (F.map : (X ⟶ Y) → _) ∘ (fun f => (t.truncGEπ n).app X ≫ f) =
      (fun f => F.map ((t.truncGEπ n).app X) ≫ f) ∘ F.map := funext fun f => F.map_comp _ _
  exact (Function.Bijective.of_comp_iff _ h₁).1 (e ▸ h₂.comp h₃)

end Plus

/-- Composition with a morphism stays bijective when both its ends are replaced by isomorphic
objects. -/
theorem bijective_comp_of_iso {C : Type*} [Category* C] {X X' Y Y' T : C} (e : X' ≅ X) (e' : Y' ≅ Y)
    {f : X ⟶ Y} (h : Function.Bijective fun g : Y ⟶ T => f ≫ g) :
    Function.Bijective fun g : Y' ⟶ T => (e.hom ≫ f ≫ e'.inv) ≫ g := by
  convert e.symm.homFromEquiv.bijective.comp (h.comp e'.homFromEquiv.bijective) using 2 with g
  simp

section Image

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D] {Ψ : A ⥤ C} {Ψ' : B ⥤ D}
  [Ψ.Additive] [Ψ'.Additive] {F : A ⥤ B} [F.Additive] {G : C ⥤ D} {L : D ⥤ C} (adj : L ⊣ G)
  (e : F ⋙ Ψ' ≅ Ψ ⋙ G) {K : ObjectProperty A} {x : A} {b : B}

include adj e in
/-- **Maps to values of an extension.**  Let `F` lie over `G`, which has a left adjoint `L`.  Let
every map from `b` to `F x` come from an object of `K`, and let `L (Ψ' b)` be approximated by images
of objects of `K`, as seen by `x` and by each object of `K`.  Then `Ψ'` is bijective on maps from
`b` to `F x` if it is so on maps to the values of `F` on `K`. -/
theorem bijective_map_obj (hx : ∀ m, K m → Function.Bijective (Ψ.map : (m ⟶ x) → _))
    (hK : ∀ m c, K m → K c → Function.Surjective (Ψ.map : (m ⟶ c) → _))
    (hfac : ∀ γ : b ⟶ F.obj x, ∃ c, K c ∧ ∃ (β : b ⟶ F.obj c) (v : c ⟶ x), β ≫ F.map v = γ)
    (hb : ∀ c, K c → Function.Bijective (Ψ'.map : (b ⟶ F.obj c) → _))
    (happ : ∀ c, K c → ∃ m, K m ∧ ∃ s : L.obj (Ψ'.obj b) ⟶ Ψ.obj m,
      (Function.Surjective fun f : Ψ.obj m ⟶ Ψ.obj c => s ≫ f) ∧
        Function.Bijective fun f : Ψ.obj m ⟶ Ψ.obj x => s ≫ f)
    (hcone : ∀ m c, K m → K c → ∀ (n : m ⟶ c) (v : c ⟶ x), n ≫ v = 0 →
      ∃ c', K c' ∧ ∃ (r : c ⟶ c') (v' : c' ⟶ x), n ≫ r = 0 ∧ r ≫ v' = v) :
    Function.Bijective (Ψ'.map : (b ⟶ F.obj x) → _) := by
  -- maps to the image of a value of `F`, transposed
  let E : ∀ c : A, (Ψ'.obj b ⟶ Ψ'.obj (F.obj c)) ≃ (L.obj (Ψ'.obj b) ⟶ Ψ.obj c) := fun c =>
    (e.app c).homToEquiv.trans (adj.homEquiv _ _).symm
  have hE : ∀ {c c' : A} (β : b ⟶ F.obj c) (v : c ⟶ c'),
      E c' (Ψ'.map (β ≫ F.map v)) = E c (Ψ'.map β) ≫ Ψ.map v := fun β v => by
    have h := e.hom.naturality v
    simp only [Functor.comp_obj, Functor.comp_map] at h
    simp only [E, Equiv.trans_apply, Iso.homToEquiv_apply, Iso.app_hom, Functor.map_comp,
      Category.assoc, h]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
  have hE₀ : ∀ c, E c 0 = 0 := fun c => by
    rw [← Ψ'.map_zero b (F.obj c), ← comp_zero (f := (0 : b ⟶ F.obj c)), ← F.map_zero c c, hE,
      Ψ.map_zero, comp_zero]
  refine ⟨(injective_iff_map_eq_zero (Ψ'.mapAddHom (X := b) (Y := F.obj x))).2 fun γ hγ => ?_,
    fun δ => ?_⟩
  · obtain ⟨c, hc, β, v, rfl⟩ := hfac γ
    obtain ⟨m, hm, s, hs, hs'⟩ := happ c hc
    obtain ⟨f, hf⟩ := hs (E c (Ψ'.map β))
    obtain ⟨n, rfl⟩ := hK m c hm hc f
    have hnv : n ≫ v = 0 := (hx m hm).1 (hs'.1 (by
      change s ≫ Ψ.map (n ≫ v) = s ≫ Ψ.map 0
      change s ≫ Ψ.map n = _ at hf
      change Ψ'.map (β ≫ F.map v) = 0 at hγ
      rw [Ψ.map_comp, ← Category.assoc, hf, ← hE, hγ, hE₀, Ψ.map_zero, comp_zero]))
    obtain ⟨c', hc', r, v', hnr, rfl⟩ := hcone m c hm hc n v hnv
    have h₀ : β ≫ F.map r = 0 := (hb c' hc').1 ((E c').injective (by
      change s ≫ Ψ.map n = _ at hf
      rw [hE, ← hf, Category.assoc, ← Ψ.map_comp, hnr, Ψ.map_zero, comp_zero, Ψ'.map_zero, hE₀]))
    rw [F.map_comp, ← Category.assoc, h₀, zero_comp]
  · obtain ⟨c, hc, -⟩ := hfac 0
    obtain ⟨m, hm, s, -, hs⟩ := happ c hc
    obtain ⟨f, hf⟩ := hs.2 (E x δ)
    obtain ⟨n, rfl⟩ := (hx m hm).2 f
    obtain ⟨β, hβ⟩ := (hb m hm).2 ((E m).symm s)
    refine ⟨β ≫ F.map n, (E x).injective ?_⟩
    rw [hE, hβ, Equiv.apply_symm_apply]
    exact hf

end Image

end ProperPushforward
