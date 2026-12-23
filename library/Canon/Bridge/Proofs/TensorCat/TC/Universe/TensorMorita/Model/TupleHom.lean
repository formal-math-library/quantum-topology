import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DiagramSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHomExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelIconExtension
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringColumn
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringEnds
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringPoint

/-!
# Strings of length one on several points

A morphism of strings of length `1` of diagrams of the Morita 3-category on finitely many points
is a family of morphisms of their restrictions to the points, and every family of strings of
length `1` on one point, with the restrictions of given diagrams as ends, is that of a string
between these diagrams: products are Deligne products, so morphisms and icons extend from the
single points.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Flake,
Laugwitz, Posur, Projection formulas and induced functors on centers of monoidal categories,
arXiv:2402.10094, Definition A.18 (after Segal, 1974).
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P]

/-- The preimages of the point under the projections are the single points. -/
theorem SegalGamma.isSingleColour_proj (m : ℕ) :
    IsSingleColour fun i : Fin m ↦ (SegalGamma.colour (SegalGamma.proj m i)).toFun fun _ ↦ true :=
  fun a x ↦ by
    simp only [SegalGamma.colour, SegalGamma.proj]
    split_ifs with h
    · simp [h]
    · simp [h]

/-- The only point of one is a single point. -/
theorem isSingleColour_one : IsSingleColour fun (_ : Fin 1) (_ : Fin 1) ↦ true := fun a x ↦
  iff_of_true rfl (Subsingleton.elim x a)

namespace LevelHom

variable {L L' : LevelData k m P}

/-- Morphisms which agree at the single points are isomorphic. -/
theorem nonempty_iso_of_single {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)
    (hL : L.IsMoritaLevel) {F G : LevelHom L L'} (e : ∀ a, F.hom (single a) = G.hom (single a)) :
    Nonempty (F ≅ G) := by
  obtain ⟨θ, hθ⟩ := exists_icon_single hs hL (F := F) (G := G) fun a ↦ eqToHom (e a)
  obtain ⟨θ', hθ'⟩ := exists_icon_single hs hL (F := G) (G := F) fun a ↦ eqToHom (e a).symm
  refine ⟨⟨θ, θ', icon_ext_single hs hL fun a ↦ ?_, icon_ext_single hs hL fun a ↦ ?_⟩⟩
  · change θ.app (single a) ≫ θ'.app (single a) = 𝟙 (F.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]
  · change θ'.app (single a) ≫ θ.app (single a) = 𝟙 (G.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]

end LevelHom

namespace moritaCondition

open LevelCondition

/-- Morphisms of strings of length `1` with given vertices on finitely many points are families of
morphisms of their restrictions to the points. -/
theorem restrictStrings_proj_bijective {V : Fin 2 → (moritaCondition k).Obj m P}
    (x y : (moritaCondition k).StringsWith V) :
    Function.Bijective fun (u : (⟨V, x⟩ : (moritaCondition k).StringCat m P (Fin 2)) ⟶ ⟨V, y⟩)
      (i : Fin m) ↦ (restrictStrings (C := moritaCondition k)
        (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id OrderHom.id).map u := by
  have hV : (V 0).1.IsMoritaLevel := (V 0).2.1
  refine ⟨fun u v h ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective u
    obtain ⟨θ, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective v
    refine congrArg _ (LevelString.hom_ext_edge (LevelHom.icon_ext_single
      (SegalGamma.isSingleColour_proj m) hV fun i ↦ ?_))
    have e := ((moritaCondition k).stringIncl fun β ↦
      (V β).pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map_injective
        (congrFun h i)
    exact congrArg (fun ζ ↦ (LevelString.Icon.app ζ (Fin.zero_le (1 : Fin 2))).app fun _ ↦ true) e
  · choose η hη using fun i ↦ ((moritaCondition k).stringIncl fun β ↦
      (V β).pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map_surjective (w i)
    obtain ⟨c, hc⟩ := LevelHom.exists_icon_single (SegalGamma.isSingleColour_proj m) hV
      (F := x.map (Fin.zero_le (1 : Fin 2))) (G := y.map (Fin.zero_le (1 : Fin 2)))
      fun i ↦ ((η i).app (Fin.zero_le (1 : Fin 2))).app fun _ ↦ true
    obtain ⟨ξ, hξ⟩ := LevelString.exists_hom_edge c
    refine ⟨((moritaCondition k).stringIncl V).map ξ, funext fun i ↦
      (congrArg (((moritaCondition k).stringIncl _).map) (LevelString.hom_ext_edge ?_)).trans
        (hη i)⟩
    refine LevelHom.icon_ext_single isSingleColour_one
      (hV.pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id) fun _ ↦ ?_
    exact (congrArg (fun ζ ↦ LevelHom.Icon.app ζ
      ((SegalGamma.colour (SegalGamma.proj m i)).toFun fun _ ↦ true)) hξ).trans (hc i)

/-- Morphisms of strings of length `1` on finitely many points are families of those on each. -/
theorem tuple_hom_bijective {a : ℕ} {f g : (moritaCondition k).stringDiagram.cat m a 1}
    (h : (moritaCondition k).stringDiagram.SameEnds f g) :
    Function.Bijective fun (u : f ⟶ g) (i : Fin m) ↦
      ((moritaCondition k).stringDiagram.restrPoint i a 1).map u := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := funext fun β ↦ by
    fin_cases β
    · exact congrFun (fst_eq (h 1).some.hom) 0
    · exact congrFun (fst_eq (h 0).some.hom) 0
  exact restrictStrings_proj_bijective (P := Fin (a + 1)) x y

/-- Strings of length `1` on the points, with restrictions of given diagrams as ends, come from a
string on all of them between these diagrams. -/
theorem exists_tuple_edge {a : ℕ} (z : Fin 2 → (moritaCondition k).stringDiagram.cat m a 0)
    (s : Fin m → (moritaCondition k).stringDiagram.cat 1 a 1)
    (h : ∀ i j, Nonempty (((moritaCondition k).stringDiagram.restrB 1 a (SimplexCategory.δ j)).obj
      (s i) ≅ ((moritaCondition k).stringDiagram.restrPoint i a 0).obj (z j))) :
    ∃ f : (moritaCondition k).stringDiagram.cat m a 1,
      (∀ j : Fin 2, Nonempty
        (((moritaCondition k).stringDiagram.restrB m a (SimplexCategory.δ j)).obj f ≅ z j)) ∧
      ∀ i, Nonempty (((moritaCondition k).stringDiagram.restrPoint i a 1).obj f ≅ s i) := by
  let A : (moritaCondition k).Obj m (Fin (a + 1)) := (z 1).1 0
  let B : (moritaCondition k).Obj m (Fin (a + 1)) := (z 0).1 0
  let φ (i : Fin m) : ColourMap 1 m := SegalGamma.colour (SegalGamma.proj m i)
  have h₀ : ∀ i, (s i).1 0 = A.pullback (φ i) OrderHom.id := fun i ↦
    congrFun (fst_eq (h i 1).some.hom) 0
  have h₁ : ∀ i, (s i).1 1 = B.pullback (φ i) OrderHom.id := fun i ↦
    congrFun (fst_eq (h i 0).some.hom) 0
  have hF : ∀ i, ∃ F : LevelHom (A.1.pullback (φ i) OrderHom.id) (B.1.pullback (φ i) OrderHom.id),
      HEq ((s i).2.map (Fin.zero_le (1 : Fin 2))) F := fun i ↦ by
    have key : ∀ {X Y X' Y' : LevelData k 1 (Fin (a + 1))} (F : LevelHom X Y), X = X' → Y = Y' →
        ∃ F' : LevelHom X' Y', HEq F F' := by
      intro X Y X' Y' F e e'
      subst e e'
      exact ⟨F, HEq.rfl⟩
    exact key _ (congrArg Subtype.val (h₀ i)) (congrArg Subtype.val (h₁ i))
  choose F hF using hF
  obtain ⟨G, hG⟩ : ∃ G : LevelHom A.1 B.1,
      ∀ i, G.hom ((φ i).toFun fun _ ↦ true) = (F i).hom fun _ ↦ true := by
    rcases m with _ | m
    · have e : A = B := Subsingleton.elim A B
      exact ⟨e ▸ LevelHom.id A.1, fun i ↦ i.elim0⟩
    · exact LevelHom.exists_levelHom A.2.1 B.2.1 φ (SegalGamma.isSingleColour_proj _) F 0
  obtain ⟨f, hf₁, hf₀, V, e₀, e₁, i₀, i₁, G', hG', rfl⟩ :=
    exists_string_ends (C := moritaCondition k) (z 1) (z 0) G
  have hA : V 0 = A := congrFun (congrArg Sigma.fst hf₁) 0
  have hB : V 1 = B := congrFun (congrArg Sigma.fst hf₀) 0
  refine ⟨⟨V, LevelString.between (V := fun β ↦ (V β).1) G' i₀ i₁⟩, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j
    · exact ⟨eqToIso hf₀⟩
    · exact ⟨eqToIso hf₁⟩
  obtain ⟨e⟩ := LevelHom.nonempty_iso_of_single isSingleColour_one
    (A.2.1.pullback (φ i) OrderHom.id) (F := G.pullback (φ i) OrderHom.id) (G := F i)
    fun _ ↦ hG i
  have key : ∀ {X Y X' Y' : LevelData k m (Fin (a + 1))} {H : LevelHom X Y} {H' : LevelHom X' Y'},
      X = X' → Y = Y' → HEq H H' →
        HEq (H.pullback (φ i) OrderHom.id) (H'.pullback (φ i) OrderHom.id) := by
    intro X Y X' Y' H H' e e' he
    subst e e'
    cases eq_of_heq he
    rfl
  exact nonempty_iso_of_vertices (funext fun β ↦ by
      fin_cases β
      · exact (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
          L.pullback (φ i) OrderHom.id) hA).trans (h₀ i).symm
      · exact (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
          L.pullback (φ i) OrderHom.id) hB).trans (h₁ i).symm) e
    (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
      L.1.pullback (φ i) OrderHom.id) hA)
    (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
      L.1.pullback (φ i) OrderHom.id) hB)
    (key (congrArg Subtype.val hA) (congrArg Subtype.val hB) hG') (hF i)

end moritaCondition

end Canon

end
