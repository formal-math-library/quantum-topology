/-
The laws of the operations that arc diagrams induce on formal complexes.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# The planar algebra laws for the operations on formal complexes

A functor `F : (∀ i, Cob3l (ks i)) ⥤ Cob3l k` that is additive in each slot *realises* the
planar composition along an arc diagram `D` when its values on smoothings and cobordisms are
those of `D`, through isomorphisms `θ` that are natural in the cobordisms.  This file shows that
the operations `BarNatan.complexOperation F` of such functors on formal complexes satisfy the
laws of a planar algebra, up to isomorphism of complexes (Bar-Natan, *Khovanov's homology for
tangles and cobordisms*, Theorem 2, part 1).

## Main results

* `BarNatan.Cob3l.natIsoOfHomMk`: two functors on a product of the categories `Cob3l`, additive
  in each slot, are naturally isomorphic as soon as their values are isomorphic naturally in
  the cobordisms.
* `BarNatan.ArcDiagram.nonempty_complexOperation_iso_of_realize`: the operation on complexes
  does not depend on the functor that realises the arc diagram.
* `BarNatan.ArcDiagram.nonempty_complexOperation_radial_iso`: the radial diagram acts as the
  identity.
* `BarNatan.ArcDiagram.nonempty_complexOperation_subst_iso`: the operation of a diagram with
  diagrams placed into its holes is the composite of the operations.
* `BarNatan.finSigmaFinEquiv_lt_of_fst_lt`, `BarNatan.finSigmaFinEquiv_lt_of_snd_lt`: the
  standard numbering of the holes of the composite diagram lists them one diagram after the
  other.
-/

open CategoryTheory

namespace BarNatan

universe v u

section Extension

variable {ι : Type} [DecidableEq ι] {ks : ι → ℕ} {E : Type u} [Category.{v} E]
  [Preadditive E]

/-- To prove a property of all morphisms of `Cob3l k` between two objects, it suffices to prove
it for zero, for the cobordisms, for sums and for negatives. -/
theorem Cob3l.hom_induction_obj {k : ℕ} {X Y : Cob3l k} {P : (X ⟶ Y) → Prop} (zero : P 0)
    (homMk : ∀ C : Cobordism X.smoothing Y.smoothing, P (Cob3l.homMk C))
    (add : ∀ f g, P f → P g → P (f + g)) (neg : ∀ f, P f → P (-f)) (f : X ⟶ Y) : P f :=
  Cob3l.hom_induction (O := X.smoothing) (O' := Y.smoothing) zero homMk add neg f

/-- Morphisms between the values of two functors on a product of the categories `Cob3l`, both
additive in each slot, that are natural with respect to the families of cobordisms are natural
with respect to all families of morphisms. -/
theorem Cob3l.naturality_of_homMk [Finite ι] {G G' : (∀ i, Cob3l (ks i)) ⥤ E}
    (hG : IsSlotAdditive G) (hG' : IsSlotAdditive G')
    (α : ∀ X : ∀ i, Cob3l (ks i), G.obj X ⟶ G'.obj X)
    (hα : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      G.map (fun i => Cob3l.homMk (C i)) ≫ α (fun i => Cob3l.of (P' i)) =
        α (fun i => Cob3l.of (P i)) ≫ G'.map (fun i => Cob3l.homMk (C i)))
    {X Y : ∀ i, Cob3l (ks i)} (f : X ⟶ Y) : G.map f ≫ α Y = α X ≫ G'.map f := by
  have key : ∀ (S : Finset ι) (f : ∀ i, X i ⟶ Y i),
      (∀ i ∉ S, ∃ C : Cobordism (X i).smoothing (Y i).smoothing, f i = Cob3l.homMk C) →
      G.map (f : X ⟶ Y) ≫ α Y = α X ≫ G'.map (f : X ⟶ Y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      choose C hC using fun i => hf i (Finset.notMem_empty i)
      obtain rfl : f = fun i => Cob3l.homMk (C i) := funext hC
      exact hα (fun i => (X i).smoothing) (fun i => (Y i).smoothing) C
    | insert i₀ S hi₀ ih =>
      intro f hf
      have hupd : ∀ g : X i₀ ⟶ Y i₀,
          G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y) := by
        intro g
        refine Cob3l.hom_induction_obj
          (P := fun g => G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) ?_ ?_ ?_ ?_ g
        · rw [hG.map_update_zero, hG'.map_update_zero, Limits.zero_comp, Limits.comp_zero]
        · intro C
          refine ih _ fun i hi => ?_
          by_cases h : i = i₀
          · subst h
            exact ⟨C, Function.update_self ..⟩
          · obtain ⟨C', hC'⟩ := hf i fun hmem => (Finset.mem_insert.1 hmem).elim h hi
            exact ⟨C', (Function.update_of_ne h _ _).trans hC'⟩
        · intro g₁ g₂ h₁ h₂
          rw [hG X Y f i₀, hG' X Y f i₀, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
        · intro g hg
          rw [hG.map_update_neg, hG'.map_update_neg, Preadditive.neg_comp, Preadditive.comp_neg,
            hg]
      have h := hupd (f i₀)
      rwa [Function.update_eq_self] at h
  cases nonempty_fintype ι
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

/-- Two functors on a product of the categories `Cob3l`, additive in each slot, whose values
are isomorphic naturally with respect to the families of cobordisms, are naturally
isomorphic. -/
noncomputable def Cob3l.natIsoOfHomMk [Finite ι] {G G' : (∀ i, Cob3l (ks i)) ⥤ E}
    (hG : IsSlotAdditive G) (hG' : IsSlotAdditive G')
    (α : ∀ X : ∀ i, Cob3l (ks i), G.obj X ≅ G'.obj X)
    (hα : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      G.map (fun i => Cob3l.homMk (C i)) ≫ (α (fun i => Cob3l.of (P' i))).hom =
        (α (fun i => Cob3l.of (P i))).hom ≫ G'.map (fun i => Cob3l.homMk (C i))) : G ≅ G' :=
  NatIso.ofComponents α fun f => Cob3l.naturality_of_homMk hG hG' (fun X => (α X).hom) hα f

end Extension

section Realization

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {k : ℕ}

/-- Two functors on cobordisms, additive in each slot, that realise the planar composition
along the same arc diagram induce isomorphic operations on formal complexes. -/
theorem ArcDiagram.nonempty_complexOperation_iso_of_realize (D : ArcDiagram ι ks k)
    {F F' : (∀ i, Cob3l (ks i)) ⥤ Cob3l k} (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (θ : ∀ P : ∀ i, Smoothing (ks i), F.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
    (hθ : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom = (θ P).hom ≫ Cob3l.homMk (D.map C))
    (θ' : ∀ P : ∀ i, Smoothing (ks i),
      F'.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
    (hθ' : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      F'.map (fun i => Cob3l.homMk (C i)) ≫ (θ' P').hom = (θ' P).hom ≫ Cob3l.homMk (D.map C))
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    Nonempty (complexOperation F Ω ≅ complexOperation F' Ω) := by
  refine ⟨complexOperationCongr hF hF' (Cob3l.natIsoOfHomMk hF hF'
    (fun X => θ (fun i => (X i).smoothing) ≪≫ (θ' (fun i => (X i).smoothing)).symm)
    fun P P' C => ?_) Ω⟩
  have h1 := hθ P P' C
  have h2 := hθ' P P' C
  change F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom ≫ (θ' P').inv =
    ((θ P).hom ≫ (θ' P).inv) ≫ F'.map (fun i => Cob3l.homMk (C i))
  have h3 : Cob3l.homMk (D.map C) ≫ (θ' P').inv =
      (θ' P).inv ≫ F'.map (fun i => Cob3l.homMk (C i)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, h3]

end Realization

section Unit

variable {k : ℕ}

/-- **The radial diagram acts as the identity on formal complexes**: a functor on cobordisms,
additive in its slot, that realises the planar composition along the radial diagram induces an
operation on formal complexes that sends every complex to an isomorphic one. -/
theorem ArcDiagram.nonempty_complexOperation_radial_iso
    {F : (∀ _ : Fin 1, Cob3l k) ⥤ Cob3l k} (hF : IsSlotAdditive F)
    (θ : ∀ P : Fin 1 → Smoothing k,
      F.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of ((ArcDiagram.radial k).smoothing P))
    (hθ : ∀ (P P' : Fin 1 → Smoothing k) (C : ∀ i, Cobordism (P i) (P' i)),
      F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom =
        (θ P).hom ≫ Cob3l.homMk ((ArcDiagram.radial k).map C))
    (Ω : Kom (Mat_ (Cob3l k))) :
    Nonempty (complexOperation F (fun _ => Ω) ≅ Ω) := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_radial_map_iso k
  have hX : ∀ X : Fin 1 → Cob3l k, X = fun _ => X default := fun X =>
    funext fun i => congrArg X (Subsingleton.elim i default)
  let α : ∀ X : Fin 1 → Cob3l k,
      F.obj X ≅ (Pi.eval (fun _ : Fin 1 => Cob3l k) default).obj X := fun X =>
    eqToIso (congrArg F.obj (hX X)) ≪≫ θ (fun _ => (X default).smoothing) ≪≫
      Cob3l.isoMk (ρ _) (ρ' _) (h1 _) (h2 _)
  refine ⟨complexOperationCongr hF isSlotAdditive_eval
    (Cob3l.natIsoOfHomMk hF isSlotAdditive_eval α ?_) (fun _ => Ω) ≪≫
    complexOperationUnitIso Ω⟩
  intro P P' C
  obtain ⟨O, rfl⟩ : ∃ O, P = fun _ => O :=
    ⟨P default, funext fun i => congrArg P (Subsingleton.elim i default)⟩
  obtain ⟨O', rfl⟩ : ∃ O', P' = fun _ => O' :=
    ⟨P' default, funext fun i => congrArg P' (Subsingleton.elim i default)⟩
  obtain ⟨C₀, rfl⟩ : ∃ C₀ : Cobordism O O', C = fun _ => C₀ :=
    ⟨C default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
  change F.map (fun _ => Cob3l.homMk C₀) ≫ (eqToHom rfl ≫ (θ fun _ => O').hom ≫
      Cob3l.homMk (ρ O')) =
    (eqToHom rfl ≫ (θ fun _ => O).hom ≫ Cob3l.homMk (ρ O)) ≫ Cob3l.homMk C₀
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc,
    hθ (fun _ => O) (fun _ => O') (fun _ => C₀), Category.assoc, Category.assoc,
    Cob3l.homMk_comp, Cob3l.homMk_comp, hn]

end Unit

section Listing

/-- The sum of the first `a` terms and the term number `a` of a finite sequence is at most the
sum of its first `b` terms, for `a < b`. -/
theorem sum_castLE_add_le {m : ℕ} (n : Fin m → ℕ) (a : ℕ) (ha : a < m) :
    ∀ b : ℕ, a + 1 ≤ b → ∀ hb : b ≤ m,
      (∑ l : Fin a, n (Fin.castLE ha.le l)) + n ⟨a, ha⟩ ≤ ∑ l : Fin b, n (Fin.castLE hb l) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    intro hb
    rw [Fin.sum_univ_castSucc]
    rfl
  | succ b _ ih =>
    intro hb
    rw [Fin.sum_univ_castSucc]
    exact (ih (Nat.le_of_succ_le hb)).trans (Nat.le_add_right _ _)

/-- The bijection `finSigmaFinEquiv` lists the pairs with an earlier first component first. -/
theorem finSigmaFinEquiv_lt_of_fst_lt {m : ℕ} {n : Fin m → ℕ} (i i' : Fin m) (j : Fin (n i))
    (j' : Fin (n i')) (h : i < i') :
    finSigmaFinEquiv ⟨i, j⟩ < finSigmaFinEquiv ⟨i', j'⟩ := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have h1 := sum_castLE_add_le n i.val i.isLt i'.val h i'.isLt.le
  have h2 : (j : ℕ) < n ⟨i.val, i.isLt⟩ := j.isLt
  exact lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (h1.trans (Nat.le_add_right _ _))

/-- The bijection `finSigmaFinEquiv` lists the pairs with a given first component in the order
of their second components. -/
theorem finSigmaFinEquiv_lt_of_snd_lt {m : ℕ} {n : Fin m → ℕ} (i : Fin m) (j j' : Fin (n i))
    (h : j < j') : finSigmaFinEquiv ⟨i, j⟩ < finSigmaFinEquiv ⟨i, j'⟩ := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  exact Nat.add_lt_add_left h _

end Listing

section Assoc

/-- A square that commutes through two isomorphisms also commutes through their inverses. -/
theorem comp_inv_eq_inv_comp {A : Type*} [Category A] {X X' Y Y' : A} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (β : X ≅ Y) (β' : X' ≅ Y') (h : a ≫ β'.hom = β.hom ≫ b) : b ≫ β'.inv = β.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι']

omit [Fintype ι] [∀ i, Fintype (κ i)] [Fintype ι'] in
/-- The inverse of a bijection from the disjoint union of linearly ordered sets, over a linearly
ordered set of slots, that lists these sets one after the other is strictly increasing for the
order `sigmaLexOrder`. -/
theorem sigmaLexOrder_symm_lt (e : (Σ i, κ i) ≃ ι')
    (he₁ : ∀ (i i' : ι) (j : κ i) (j' : κ i'), i < i' → e ⟨i, j⟩ < e ⟨i', j'⟩)
    (he₂ : ∀ (i : ι) (j j' : κ i), j < j' → e ⟨i, j⟩ < e ⟨i, j'⟩) (c c' : ι') (h : c < c') :
    (sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))).lt (e.symm c) (e.symm c') := by
  have hmono : ∀ x y : Σ i, κ i,
      (sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))).lt x y → e x < e y := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rcases Sigma.lex_iff.1 h with h | ⟨hi, h⟩
    · exact he₁ i i' j j' h
    · have hi' : i = i' := hi
      subst hi'
      exact he₂ i j j' h
  rcases @lt_trichotomy _ (sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i)))
    (e.symm c) (e.symm c') with h' | h' | h'
  · exact h'
  · exact absurd (e.symm.injective h') (ne_of_lt h)
  · have h2 := hmono _ _ h'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact absurd h (lt_asymm h2)

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (e : (Σ i, κ i) ≃ ι')
  (he₁ : ∀ (i i' : ι) (j : κ i) (j' : κ i'), i < i' → e ⟨i, j⟩ < e ⟨i', j'⟩)
  (he₂ : ∀ (i : ι) (j j' : κ i), j < j' → e ⟨i, j⟩ < e ⟨i, j'⟩)
  {G : (∀ i, Cob3l (ks i)) ⥤ Cob3l k}
  (θG : ∀ P : ∀ i, Smoothing (ks i), G.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
  (hθG : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
    G.map (fun i => Cob3l.homMk (C i)) ≫ (θG P').hom = (θG P).hom ≫ Cob3l.homMk (D.map C))
  {F : ∀ i, (∀ j, Cob3l (ls i j)) ⥤ Cob3l (ks i)}
  (θF : ∀ (i : ι) (P : ∀ j, Smoothing (ls i j)),
    (F i).obj (fun j => Cob3l.of (P j)) ≅ Cob3l.of ((E i).smoothing P))
  (hθF : ∀ (i : ι) (P P' : ∀ j, Smoothing (ls i j)) (C : ∀ j, Cobordism (P j) (P' j)),
    (F i).map (fun j => Cob3l.homMk (C j)) ≫ (θF i P').hom =
      (θF i P).hom ≫ Cob3l.homMk ((E i).map C))
  {H : (∀ c : ι', Cob3l (ls (e.symm c).1 (e.symm c).2)) ⥤ Cob3l k}
  (θH : ∀ P : ∀ c : ι', Smoothing (ls (e.symm c).1 (e.symm c).2),
    H.obj (fun c => Cob3l.of (P c)) ≅ Cob3l.of (((D.subst E).reindex e).smoothing P))
  (hθH : ∀ (P P' : ∀ c : ι', Smoothing (ls (e.symm c).1 (e.symm c).2))
    (C : ∀ c, Cobordism (P c) (P' c)),
    H.map (fun c => Cob3l.homMk (C c)) ≫ (θH P').hom =
      (θH P).hom ≫ Cob3l.homMk (((D.subst E).reindex e).map C))
  (ψ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
    Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩) ≅
      Cob3l.of (((D.subst E).reindex e).smoothing fun c => O (e.symm c)))
  (hψ : ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
    (ψ O).hom ≫ Cob3l.homMk (((D.subst E).reindex e).map fun c => C (e.symm c)) =
      Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) ≫ (ψ O').hom)

include he₁ he₂ hθG hθF hθH hψ in
/-- **The operations on formal complexes are associative**: let `G`, `F i` and `H` be functors
on cobordisms, additive in each slot, that realise the planar composition along an arc diagram
`D`, along arc diagrams `E i` placed into the holes of `D`, and along the resulting diagram with
its holes listed one diagram `E i` after the other.  Then the operation of `H` on a family of
formal complexes is isomorphic to the operation of `G` on the results of the operations of the
`F i`. -/
theorem ArcDiagram.nonempty_complexOperation_subst_iso (hG : IsSlotAdditive G)
    (hF : ∀ i, IsSlotAdditive (F i)) (hH : IsSlotAdditive H)
    (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    Nonempty (complexOperation H (fun c => Ω (e.symm c).1 (e.symm c).2) ≅
      complexOperation G fun i => complexOperation (F i) (Ω i)) := by
  let lo : LinearOrder (Σ i, κ i) := sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))
  let A : (∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
    slotComp (C := fun x : Σ i, κ i => Cob3l (ls x.1 x.2)) e.symm H
  let B : (∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
    sigmaComp (C := fun x : Σ i, κ i => Cob3l (ls x.1 x.2)) (Equiv.refl _) F G
  have hA : IsSlotAdditive A := isSlotAdditive_slotComp e.symm hH
  have hB : IsSlotAdditive B := isSlotAdditive_sigmaComp (Equiv.refl _) hF hG
  let α : ∀ X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2), A.obj X ≅ B.obj X := fun X =>
    θH (fun c => (X (e.symm c)).smoothing) ≪≫ (ψ fun x => (X x).smoothing).symm ≪≫
      (θG fun i => (E i).smoothing fun j => (X ⟨i, j⟩).smoothing).symm ≪≫
      G.mapIso (Pi.isoMk fun i => (θF i fun j => (X ⟨i, j⟩).smoothing).symm)
  have hα : ∀ (P P' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
      (C : ∀ x, Cobordism (P x) (P' x)),
      A.map (fun x => Cob3l.homMk (C x)) ≫ (α fun x => Cob3l.of (P' x)).hom =
        (α fun x => Cob3l.of (P x)).hom ≫ B.map (fun x => Cob3l.homMk (C x)) := by
    intro P P' C
    have s1 := hθH (fun c => P (e.symm c)) (fun c => P' (e.symm c)) (fun c => C (e.symm c))
    have s2 := comp_inv_eq_inv_comp (ψ P) (ψ P') (hψ P P' C).symm
    have s3 := comp_inv_eq_inv_comp (θG fun i => (E i).smoothing fun j => P ⟨i, j⟩)
      (θG fun i => (E i).smoothing fun j => P' ⟨i, j⟩)
      (hθG _ _ fun i => (E i).map fun j => C ⟨i, j⟩)
    have s4 : G.map (fun i => Cob3l.homMk ((E i).map fun j => C ⟨i, j⟩)) ≫
        G.map (fun i => (θF i fun j => P' ⟨i, j⟩).inv) =
        G.map (fun i => (θF i fun j => P ⟨i, j⟩).inv) ≫
          G.map (fun i => (F i).map (fun j => Cob3l.homMk (C ⟨i, j⟩))) := by
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (funext fun i => comp_inv_eq_inv_comp (θF i fun j => P ⟨i, j⟩)
        (θF i fun j => P' ⟨i, j⟩) (hθF i _ _ fun j => C ⟨i, j⟩))
    change H.map (fun c => Cob3l.homMk (C (e.symm c))) ≫
        (θH fun c => P' (e.symm c)).hom ≫ (ψ P').inv ≫
          (θG fun i => (E i).smoothing fun j => P' ⟨i, j⟩).inv ≫
            G.map (fun i => (θF i fun j => P' ⟨i, j⟩).inv) =
      ((θH fun c => P (e.symm c)).hom ≫ (ψ P).inv ≫
          (θG fun i => (E i).smoothing fun j => P ⟨i, j⟩).inv ≫
            G.map (fun i => (θF i fun j => P ⟨i, j⟩).inv)) ≫
        G.map (fun i => (F i).map (fun j => Cob3l.homMk (C ⟨i, j⟩)))
    rw [← Category.assoc, s1, Category.assoc, ← Category.assoc (Cob3l.homMk _), s2,
      Category.assoc, ← Category.assoc (Cob3l.homMk _), s3, Category.assoc, s4]
    simp only [Category.assoc]
  exact ⟨(complexOperationSlotIso e.symm (sigmaLexOrder_symm_lt e he₁ he₂) hH
      (fun x : Σ i, κ i => Ω x.1 x.2)).symm ≪≫
    complexOperationCongr hA hB (Cob3l.natIsoOfHomMk hA hB α hα) (fun x => Ω x.1 x.2) ≪≫
    complexOperationSigmaIso (Equiv.refl _)
      (fun i i' j j' h => sigmaLexOrder_lt_of_lt _ i i' j j' h)
      (fun i j j' h => (sigmaLexOrder_lt_iff _ i j j').2 h) hF hG (fun x => Ω x.1 x.2)⟩

end Assoc

end BarNatan
