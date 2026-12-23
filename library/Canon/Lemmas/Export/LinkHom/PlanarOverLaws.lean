import Canon.Export.LinkHom.PlanarOver
import Canon.Lemmas.BarNatan.OperationBaseChange
import Canon.Lemmas.BarNatan.PlanarAlgebraLaws

/-!
# The planar algebra laws over a commutative ring

The planar composition of undotted cobordisms over a commutative ring satisfies the laws of a
planar algebra up to natural isomorphism: a radial diagram acts as the identity, and the diagram
that arises by placing diagrams into the holes of another acts by the composite of their actions.
The induced operations on formal complexes satisfy the same laws, and the bracket of a composite
tangle diagram, read over the ring, is the operation applied to the brackets of the pieces.

## Main results

* `Export.nonempty_cobordismOverOp_radial`, `Export.nonempty_complexOverOp_radial`
* `Export.exists_cobordismOverOp_subst`, `Export.nonempty_complexOverOp_subst`
* `Export.nonempty_bracketOver_iso`
-/

open CategoryTheory BarNatan

universe v u

noncomputable section

namespace Export

variable (R : Type) [CommRing R]

variable {R} in
/-- The smoothing that an object over `R` is. -/
def Cob3lOver.smoothing {k : ℕ} (X : Cob3lOver R k) : Smoothing k :=
  Cob3.smoothing (show CategoryTheory.Quotient (localRelOver R k) from X).as

/-- The class over `R` of a cobordism. -/
abbrev overMk {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (cobClassOver R k).obj (Cob3.of O) ⟶ (cobClassOver R k).obj (Cob3.of O') :=
  (cobClassOver R k).map (Cob3.homMk C)

/-- The class over `R` of an integral class of a cobordism. -/
theorem cob3lToOver_map_homMk {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (cob3lToOver R k).map (Cob3l.homMk C) = overMk R C :=
  congrArg (CategoryTheory.Quotient.functor (localRelOver R k)).map
    (Cob3.changeCoeff_map_freeMk C)

variable {R}

/-- A property of the morphisms over `R` that holds for zero and the multiples of cobordisms and
is kept by sums holds for all. -/
theorem Cob3lOver.hom_induction {k : ℕ} {X Y : Cob3lOver R k} {P : (X ⟶ Y) → Prop} (zero : P 0)
    (smul : ∀ (r : R) (C : Cobordism X.smoothing Y.smoothing),
      P (r • overMk R C))
    (add : ∀ f g, P f → P g → P (f + g)) (f : X ⟶ Y) : P f := by
  let F := CategoryTheory.Quotient.functor (localRelOver R k)
  have : F.Linear R := Quotient.linear_functor R _ (localRelOver_smul R k)
  obtain ⟨g, rfl⟩ := F.map_surjective (X := X.as) (Y := Y.as) f
  refine Finsupp.induction_linear
    (motive := fun g : Cobordism X.smoothing Y.smoothing →₀ R =>
      P (F.map (X := X.as) (Y := Y.as) g)) g ?_ ?_ ?_
  · exact (F.map_zero X.as Y.as).symm ▸ zero
  · intro g₁ g₂ h₁ h₂
    exact (F.map_add (X := X.as) (Y := Y.as) (f := g₁) (g := g₂)).symm ▸ add _ _ h₁ h₂
  · intro C r
    have e : F.map (X := X.as) (Y := Y.as) (Finsupp.single C r) = r • overMk R C :=
      (congrArg F.map (single_eq_smul_map R (Cob3.homMk C) r)).trans (F.map_smul r _)
    exact e.symm ▸ smul r C

section Natural

variable {ι : Type} [Finite ι] [DecidableEq ι] {ks : ι → ℕ} {E : Type u} [Category.{v} E]
  [Preadditive E]

/-- Morphisms between the values of two functors, additive in each slot, that are natural in the
families of multiples of cobordisms are natural in all families of morphisms. -/
theorem naturality_of_smul_overMk {G G' : (∀ i, Cob3lOver R (ks i)) ⥤ E}
    (hG : IsSlotAdditive G) (hG' : IsSlotAdditive G')
    (α : ∀ X : ∀ i, Cob3lOver R (ks i), G.obj X ⟶ G'.obj X)
    {X Y : ∀ i, Cob3lOver R (ks i)}
    (hα : ∀ (r : ι → R)
      (C : ∀ i, Cobordism (X i).smoothing (Y i).smoothing),
      G.map (fun i => r i • overMk R (C i) : X ⟶ Y) ≫ α Y =
        α X ≫ G'.map (fun i => r i • overMk R (C i) : X ⟶ Y)) (f : X ⟶ Y) :
    G.map f ≫ α Y = α X ≫ G'.map f := by
  have key : ∀ (S : Finset ι) (f : ∀ i, X i ⟶ Y i),
      (∀ i ∉ S, ∃ (r : R) (C : Cobordism (X i).smoothing (Y i).smoothing),
        f i = r • overMk R C) →
      G.map (f : X ⟶ Y) ≫ α Y = α X ≫ G'.map (f : X ⟶ Y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      choose r C hC using fun i => hf i (Finset.notMem_empty i)
      obtain rfl : f = fun i => r i • overMk R (C i) := funext hC
      exact hα r C
    | insert i₀ S hi₀ ih =>
      intro f hf
      have hupd : ∀ g : X i₀ ⟶ Y i₀,
          G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y) := by
        intro g
        refine Cob3lOver.hom_induction
          (P := fun g => G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) ?_ ?_ ?_ g
        · rw [hG.map_update_zero, hG'.map_update_zero, Limits.zero_comp, Limits.comp_zero]
        · intro r C
          refine ih _ fun i hi => ?_
          by_cases h : i = i₀
          · subst h
            exact ⟨r, C, Function.update_self ..⟩
          · obtain ⟨r', C', hC'⟩ := hf i fun hmem => (Finset.mem_insert.1 hmem).elim h hi
            exact ⟨r', C', (Function.update_of_ne h _ _).trans hC'⟩
        · intro g₁ g₂ h₁ h₂
          rw [hG X Y f i₀, hG' X Y f i₀, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
      have h := hupd (f i₀)
      rwa [Function.update_eq_self] at h
  cases nonempty_fintype ι
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

end Natural

section Diagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

variable (R) in
/-- The operation of a planar wiring diagram at a family of multiples of cobordisms. -/
theorem arcDiagramOverOp_map_smul (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (r : ι → R) (C : ∀ i, Cobordism (O i) (O' i)) :
    (arcDiagramOverOp R D hD).map (X := fun i => (cobClassOver R (ks i)).obj (Cob3.of (O i)))
        (Y := fun i => (cobClassOver R (ks i)).obj (Cob3.of (O' i)))
        (fun i => r i • overMk R (C i)) = (∏ i, r i) • overMk R (D.map C) := by
  have hlin : ∀ i, (CategoryTheory.Quotient.functor (localRelOver R (ks i))).Linear R := fun i =>
    Quotient.linear_functor R _ (localRelOver_smul R (ks i))
  have e : (fun i => r i • overMk R (C i)) = fun i =>
      (CategoryTheory.Quotient.functor (localRelOver R (ks i))).map
        (r i • (Free.embedding R (Cob3 (ks i))).map (Cob3.homMk (C i))) :=
    funext fun i =>
      ((CategoryTheory.Quotient.functor (localRelOver R (ks i))).map_smul (r i) _).symm
  have h₁ := (congrArg (arcDiagramOverOp R D hD).map e).trans
    (multiLiftLin_map_functor_map R (fun i => localRelOver R (ks i)) (arcDiagramCob R D hD)
      (killsRelLin_cob R D hD) (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) _)
  have h₂ := (multiExtLin R (arcDiagramCob R D hD) (fun i => Cob3.of (O i))
    fun i => Cob3.of (O' i)).map_smul_univ r
      fun i => (Free.embedding R (Cob3 (ks i))).map (Cob3.homMk (C i))
  have h₃ : multiExtLin R (arcDiagramCob R D hD) (fun i => Cob3.of (O i))
      (fun i => Cob3.of (O' i))
      (fun i => (Free.embedding R (Cob3 (ks i))).map (Cob3.homMk (C i))) = overMk R (D.map C) :=
    (multiExtLin_map R _ (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) _).trans
      ((congrArg (cob3lToOver R k).map (D.coblOp_map hD C)).trans (cob3lToOver_map_homMk R _))
  exact h₁.trans (h₂.trans (congrArg ((∏ i, r i) • ·) h₃))

variable (R) in
/-- The operation of a planar wiring diagram is additive in each hole. -/
theorem isSlotAdditive_arcDiagramOverOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    IsSlotAdditive (arcDiagramOverOp R D hD) :=
  isSlotAdditive_multiLiftLin R (fun i => localRelOver R (ks i)) _ _

end Diagram

section Radial

variable (R) {k : ℕ}

/-- **A radial diagram acts as the identity** on smoothings and cobordisms over `R`, up to a
natural isomorphism. -/
theorem nonempty_arcDiagramOverOp_radial (h : (ArcDiagram.radial k).IsDrawable) :
    Nonempty (arcDiagramOverOp R (ArcDiagram.radial k) h ≅
      Pi.eval (fun _ : Fin 1 => Cob3lOver R k) default) := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_radial_map_iso k
  have hX : ∀ X : Fin 1 → Cob3lOver R k, X = fun _ => X default := fun X =>
    funext fun i => congrArg X (Subsingleton.elim i default)
  let β : ∀ O : Smoothing k, (cobClassOver R k).obj
      (Cob3.of ((ArcDiagram.radial k).smoothing fun _ => O)) ≅
        (cobClassOver R k).obj (Cob3.of O) := fun O =>
    (cobClassOver R k).mapIso ⟨Cob3.homMk (ρ O), Cob3.homMk (ρ' O), h1 O, h2 O⟩
  let α : ∀ X : Fin 1 → Cob3lOver R k, (arcDiagramOverOp R (ArcDiagram.radial k) h).obj X ≅
      (Pi.eval (fun _ : Fin 1 => Cob3lOver R k) default).obj X := fun X =>
    eqToIso (congrArg (arcDiagramOverOp R (ArcDiagram.radial k) h).obj (hX X)) ≪≫
      β (X default).smoothing
  refine ⟨NatIso.ofComponents α fun {X Y} f => naturality_of_smul_overMk
    (isSlotAdditive_arcDiagramOverOp R _ h) isSlotAdditive_eval (fun X => (α X).hom) ?_ f⟩
  obtain ⟨X, rfl⟩ : ∃ X₀, X = fun _ => X₀ := ⟨_, hX X⟩
  obtain ⟨Y, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ := ⟨_, hX Y⟩
  intro r C
  obtain ⟨C, rfl⟩ : ∃ C₀, C = fun _ => C₀ :=
    ⟨C default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
  have h₁ := arcDiagramOverOp_map_smul R (ArcDiagram.radial k) h r fun _ => C
  have h₂ : overMk R ((ArcDiagram.radial k).map fun _ : Fin 1 => C) ≫ overMk R (ρ _) =
      overMk R (ρ _) ≫ overMk R C := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (cobClassOver R k).map (hn _ _ C).symm
  refine (congrArg (· ≫ (α _).hom) h₁).trans ?_
  change ((∏ i, r i) • overMk R ((ArcDiagram.radial k).map fun _ : Fin 1 => C)) ≫
      eqToHom rfl ≫ overMk R (ρ _) = (eqToHom rfl ≫ overMk R (ρ _)) ≫ (r default • overMk R C)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Linear.comp_smul,
    Fintype.prod_unique, ← h₂, ← Linear.smul_comp]

/-- A radial planar arc diagram acts as the identity on smoothings and cobordisms over `R`, up to
a natural isomorphism. -/
theorem nonempty_cobordismOverOp_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) :
    Nonempty (cobordismOverOp R D ≅ Pi.eval (fun _ : Fin 1 => Cob3lOver R k) default) := by
  have key : ∀ (D' : ArcDiagram (Fin 1) (fun _ => k) k) (h' : D'.IsDrawable),
      D' = ArcDiagram.radial k → Nonempty (arcDiagramOverOp R D' h' ≅
        Pi.eval (fun _ : Fin 1 => Cob3lOver R k) default) := by
    rintro _ h' rfl
    exact nonempty_arcDiagramOverOp_radial R h'
  exact key _ D.planar hD

/-- A radial diagram acts as the identity on formal complexes over `R`, up to isomorphism. -/
theorem nonempty_complexOverOp_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (Cob3lOver R k))) :
    Nonempty (complexOverOp R D (fun _ => Ω) ≅ Ω) := by
  obtain ⟨α⟩ := nonempty_cobordismOverOp_radial R D hD
  rw [complexOverOp_eq]
  exact ⟨complexOperationCongr (isSlotAdditive_cobordismOverOp R D) isSlotAdditive_eval α
    (fun _ => Ω) ≪≫ complexOperationUnitIso Ω⟩

end Radial

section Subst

variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι']

variable (R) in
/-- At multiples of cobordisms the operation of a substituted diagram is, through an isomorphism
of integral classes, the composite of the operations. -/
theorem arcDiagramOverOp_map_subst (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ((D.subst E).reindex e).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (r : (Σ i, κ i) → R)
    (C : ∀ x, Cobordism (O x) (O' x))
    {p : Cob3l.of (((D.subst E).reindex e).smoothing fun c => O (e.symm c)) ⟶
      Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩)}
    {p' : Cob3l.of (((D.subst E).reindex e).smoothing fun c => O' (e.symm c)) ⟶
      Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => O' ⟨i, j⟩)}
    (hp : Cob3l.homMk (((D.subst E).reindex e).map fun c => C (e.symm c)) ≫ p' =
      p ≫ Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩)) :
    (arcDiagramOverOp R ((D.subst E).reindex e) h).map
        (X := fun c => (cobClassOver R _).obj (Cob3.of (O (e.symm c))))
        (Y := fun c => (cobClassOver R _).obj (Cob3.of (O' (e.symm c))))
        (fun c => r (e.symm c) • overMk R (C (e.symm c))) ≫ (cob3lToOver R k).map p' =
      (cob3lToOver R k).map p ≫ (arcDiagramOverOp R D hD).map
        (X := fun i => (arcDiagramOverOp R (E i) (hE i)).obj
          fun j => (cobClassOver R _).obj (Cob3.of (O ⟨i, j⟩)))
        (Y := fun i => (arcDiagramOverOp R (E i) (hE i)).obj
          fun j => (cobClassOver R _).obj (Cob3.of (O' ⟨i, j⟩)))
        (fun i => (arcDiagramOverOp R (E i) (hE i)).map
          (X := fun j => (cobClassOver R _).obj (Cob3.of (O ⟨i, j⟩)))
          (Y := fun j => (cobClassOver R _).obj (Cob3.of (O' ⟨i, j⟩)))
          fun j => r ⟨i, j⟩ • overMk R (C ⟨i, j⟩)) := by
  have h₁ := arcDiagramOverOp_map_smul R ((D.subst E).reindex e) h (fun c => r (e.symm c))
    fun c => C (e.symm c)
  have h₂ := (congrArg (arcDiagramOverOp R D hD).map (funext fun i =>
      arcDiagramOverOp_map_smul R (E i) (hE i) (fun j => r ⟨i, j⟩) fun j => C ⟨i, j⟩)).trans
        (arcDiagramOverOp_map_smul R D hD (fun i => ∏ j, r ⟨i, j⟩) _)
  have h₃ : overMk R (((D.subst E).reindex e).map fun c => C (e.symm c)) ≫
      (cob3lToOver R k).map p' = (cob3lToOver R k).map p ≫
        overMk R (D.map fun i => (E i).map fun j => C ⟨i, j⟩) :=
    (congrArg (· ≫ _) (cob3lToOver_map_homMk R _).symm).trans
      (((cob3lToOver R k).map_comp _ _).symm.trans ((congrArg (cob3lToOver R k).map hp).trans
        (((cob3lToOver R k).map_comp _ _).trans
          (congrArg (_ ≫ ·) (cob3lToOver_map_homMk R _)))))
  have h₄ : ∏ c, r (e.symm c) = ∏ i, ∏ j, r ⟨i, j⟩ :=
    (e.symm.prod_comp r).trans (Fintype.prod_sigma _)
  refine (congrArg (· ≫ _) (h₁.trans (congrArg (· • _) h₄))).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
  exact (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (_ • ·) h₃).trans
    (Linear.comp_smul _ _ _ _ _ _).symm)

/-- **Placing diagrams into the holes of a diagram composes their actions** on smoothings and
cobordisms over `R`, up to a natural isomorphism. -/
theorem nonempty_arcDiagramOverOp_subst (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ((D.subst E).reindex e).IsDrawable) :
    Nonempty (slotComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2)) e.symm
        (arcDiagramOverOp R ((D.subst E).reindex e) h) ≅
      sigmaComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2)) (Equiv.refl _)
        (fun i => arcDiagramOverOp R (E i) (hE i)) (arcDiagramOverOp R D hD)) := by
  let lo : LinearOrder (Σ i, κ i) := sigmaLexOrder fun i => inferInstance
  obtain ⟨ψ, hψ⟩ := hD.exists_nested_iso_reindex_subst hE e
  have hA := isSlotAdditive_slotComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2)) e.symm
    (isSlotAdditive_arcDiagramOverOp R ((D.subst E).reindex e) h)
  have hB := isSlotAdditive_sigmaComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2))
    (Equiv.refl _) (fun i => isSlotAdditive_arcDiagramOverOp R (E i) (hE i))
    (isSlotAdditive_arcDiagramOverOp R D hD)
  let α : ∀ X : ∀ x : Σ i, κ i, Cob3lOver R (ls x.1 x.2),
      (slotComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2)) e.symm
        (arcDiagramOverOp R ((D.subst E).reindex e) h)).obj X ≅
      (sigmaComp (C := fun x : Σ i, κ i => Cob3lOver R (ls x.1 x.2)) (Equiv.refl _)
        (fun i => arcDiagramOverOp R (E i) (hE i)) (arcDiagramOverOp R D hD)).obj X :=
    fun X => (cob3lToOver R k).mapIso (ψ fun x => (X x).smoothing).symm
  have key : ∀ (X Y : ∀ x : Σ i, κ i, Cob3lOver R (ls x.1 x.2)) (f : X ⟶ Y), _ := fun X Y f =>
    naturality_of_smul_overMk hA hB (fun X => (α X).hom) (fun r C =>
      arcDiagramOverOp_map_subst R D hD E hE e h r C
        (comp_inv_eq_inv_comp _ _ (hψ _ _ C).symm)) f
  exact ⟨NatIso.ofComponents α fun {X Y} f => key X Y f⟩

end Subst

section Complexes

variable {k d : ℕ} {ks : Fin d → ℕ}

variable (R) in
/-- The operations of planar wiring diagrams on formal complexes over `R` are associative. -/
theorem nonempty_complexOperation_arcDiagramOverOp_subst (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}
    (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (Cob3lOver R (ls i j)))) :
    Nonempty (complexOperation (arcDiagramOverOp R ((D.subst E).reindex finSigmaFinEquiv) h)
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOperation (arcDiagramOverOp R D hD)
        fun i => complexOperation (arcDiagramOverOp R (E i) (hE i)) (Ω i)) := by
  let ls' : ∀ i, LinearOrder (Fin (n i)) := fun i => inferInstance
  let lo : LinearOrder (Σ i, Fin (n i)) := sigmaLexOrder ls'
  obtain ⟨α⟩ := nonempty_arcDiagramOverOp_subst (R := R) D hD E hE finSigmaFinEquiv h
  have hH := isSlotAdditive_arcDiagramOverOp R _ h
  have hF := fun i => isSlotAdditive_arcDiagramOverOp R (E i) (hE i)
  have hG := isSlotAdditive_arcDiagramOverOp R D hD
  exact ⟨(complexOperationSlotIso (C := fun x : Σ i, Fin (n i) => Cob3lOver R (ls x.1 x.2))
      finSigmaFinEquiv.symm (sigmaLexOrder_symm_lt finSigmaFinEquiv
        (fun i i' j j' h => finSigmaFinEquiv_lt_of_fst_lt i i' j j' h)
        fun i j j' h => finSigmaFinEquiv_lt_of_snd_lt i j j' h) hH
      (fun x : Σ i, Fin (n i) => Ω x.1 x.2)).symm ≪≫
    complexOperationCongr (isSlotAdditive_slotComp finSigmaFinEquiv.symm hH)
      (isSlotAdditive_sigmaComp (C := fun x : Σ i, Fin (n i) => Cob3lOver R (ls x.1 x.2))
        (Equiv.refl _) hF hG) α (fun x => Ω x.1 x.2) ≪≫
    complexOperationSigmaIso (C := fun x : Σ i, Fin (n i) => Cob3lOver R (ls x.1 x.2))
      (Equiv.refl _) (fun i i' j j' h => sigmaLexOrder_lt_of_lt ls' i i' j j' h)
      (fun i j j' h => (sigmaLexOrder_lt_iff ls' i j j').2 h) hF hG (fun x => Ω x.1 x.2)⟩

/-- **Placing planar arc diagrams into the holes of another composes their actions** on smoothings
and on morphisms over `R`, up to isomorphisms that are natural in the morphisms. -/
theorem exists_cobordismOverOp_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (hF : D.IsSubst E finSigmaFinEquiv F) :
    ∃ ψ : ∀ X : ∀ i j, Cob3lOver R (ls i j),
        (cobordismOverOp R F).obj
            (fun c => X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
          (cobordismOverOp R D).obj fun i => (cobordismOverOp R (E i)).obj (X i),
      ∀ (X Y : ∀ i j, Cob3lOver R (ls i j)) (f : ∀ i j, X i j ⟶ Y i j),
        (cobordismOverOp R F).map
            (X := fun c => X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
            (Y := fun c => Y (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
            (fun c => f (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≫ (ψ Y).hom =
          (ψ X).hom ≫ (cobordismOverOp R D).map
            (X := fun i => (cobordismOverOp R (E i)).obj (X i))
            (Y := fun i => (cobordismOverOp R (E i)).obj (Y i))
            fun i => (cobordismOverOp R (E i)).map (f i) := by
  have key : ∀ (F' : ArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
      (h : F'.IsDrawable), F' = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex
        finSigmaFinEquiv →
      Nonempty (slotComp (C := fun x : Σ i, Fin (n i) => Cob3lOver R (ls x.1 x.2))
          finSigmaFinEquiv.symm (arcDiagramOverOp R F' h) ≅
        sigmaComp (C := fun x : Σ i, Fin (n i) => Cob3lOver R (ls x.1 x.2)) (Equiv.refl _)
          (fun i => cobordismOverOp R (E i)) (cobordismOverOp R D)) := by
    rintro _ h rfl
    exact nonempty_arcDiagramOverOp_subst D.toArcDiagram D.planar
      (fun i => (E i).toArcDiagram) (fun i => (E i).planar) finSigmaFinEquiv h
  obtain ⟨α⟩ := key _ F.planar hF.toArcDiagram_eq
  exact ⟨fun X => α.app fun x => X x.1 x.2, fun X Y f => α.hom.naturality
    (X := fun x : Σ i, Fin (n i) => X x.1 x.2) (Y := fun x => Y x.1 x.2) fun x => f x.1 x.2⟩

/-- **The operations on formal complexes over `R` are associative**, up to isomorphism. -/
theorem nonempty_complexOverOp_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (hF : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (Cob3lOver R (ls i j)))) :
    Nonempty (complexOverOp R F
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOverOp R D fun i => complexOverOp R (E i) (Ω i)) := by
  have key : ∀ (F' : ArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
      (h : F'.IsDrawable), F' = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex
        finSigmaFinEquiv →
      Nonempty (complexOperation (arcDiagramOverOp R F' h)
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        complexOperation (arcDiagramOverOp R D.toArcDiagram D.planar) fun i =>
          complexOperation (arcDiagramOverOp R (E i).toArcDiagram (E i).planar) (Ω i)) := by
    rintro _ h rfl
    exact nonempty_complexOperation_arcDiagramOverOp_subst R D.toArcDiagram D.planar
      (fun i => (E i).toArcDiagram) (fun i => (E i).planar) h Ω
  rw [complexOverOp_eq, complexOverOp_eq,
    show (fun i => complexOverOp R (E i) (Ω i)) = _ from
      funext fun i => complexOverOp_eq R (E i) (Ω i)]
  exact key _ F.planar hF.toArcDiagram_eq

variable (R) in
/-- Integral classes of cobordisms, read over `R`, are glued as over the integers. -/
theorem nonempty_coblOp_cob3lToOver (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) :
    Nonempty (D.coblOp hD ⋙ cob3lToOver R k ≅
      Functor.pi (fun i => cob3lToOver R (ks i)) ⋙ arcDiagramOverOp R D hD) := by
  have := cob3lToOver_additive R k
  have : ∀ i, (cob3lToOver R (ks i)).Additive := fun i => cob3lToOver_additive R (ks i)
  have hL : IsSlotAdditive (Functor.pi (fun i => cob3lToOver R (ks i)) ⋙
      arcDiagramOverOp R D hD) := fun X Y f i g h => by
    have e : ∀ u : X i ⟶ Y i,
        (Functor.pi fun i => cob3lToOver R (ks i)).map (Function.update f i u : X ⟶ Y) =
          Function.update ((Functor.pi fun i => cob3lToOver R (ks i)).map f) i
            ((cob3lToOver R (ks i)).map u) := fun u =>
      funext fun j => Function.apply_update (fun j e => (cob3lToOver R (ks j)).map e) f i u j
    simp only [Functor.comp_map, e, (cob3lToOver R (ks i)).map_add]
    exact isSlotAdditive_arcDiagramOverOp R D hD _ _ _ i _ _
  have hR : IsSlotAdditive (D.coblOp hD ⋙ cob3lToOver R k) := fun X Y f i g h => by
    simp only [Functor.comp_map, D.isSlotAdditive_coblOp hD X Y f i g h,
      (cob3lToOver R k).map_add]
  refine ⟨Cob3l.natIsoOfHomMk hR hL (fun _ => Iso.refl _) fun P P' C =>
    (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)⟩
  have h := arcDiagramOverOp_map_smul R D hD (fun _ => 1) C
  rw [Finset.prod_const_one, one_smul] at h
  refine ((congrArg (cob3lToOver R k).map (D.coblOp_map hD C)).trans
    (cob3lToOver_map_homMk R _)).trans (h.symm.trans ?_)
  exact congrArg (arcDiagramOverOp R D hD).map (funext fun i =>
    (one_smul R _).trans (cob3lToOver_map_homMk R (C i)).symm)

end Complexes

section TangleDiagrams

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

variable (R) in
instance cob3lToOver.instAdditive (k : ℕ) : (cob3lToOver R k).Additive :=
  cob3lToOver_additive R k

variable (R) in
/-- The Khovanov bracket of an oriented tangle diagram, read over `R`. -/
def bracketOver (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) : Kom (Mat_ (Cob3lOver R s.length)) :=
  (komMapMat (cob3lToOver R s.length)).obj ((toKob s.length).obj (khovanovBracket T lo so))

/-- **The bracket over `R` of a composite tangle diagram is the operation of the planar arc
diagram applied to the brackets of the pieces**, up to isomorphism. -/
theorem nonempty_bracketOver_iso (D : PlanarArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hO : D.toArcDiagram.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).Crossing)
    (so : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (bracketOver R (D.toArcDiagram.wireActOriented D.planar hO T) lo so ≅
      complexOverOp R D fun i => bracketOver R (T i) (lo' i) (so' i)) := by
  have e : ∀ {s : List Bool} (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
      (so : LinearOrder T.State), bracketOver R T lo so =
        (komMapMat (cob3lToOver R s.length)).obj (bracket T lo so) := fun T lo so =>
    congrArg (komMapMat (cob3lToOver R _)).obj
      (toKob_obj_khovanovBracket_of_isCommCube T T.cubeFreeMap_comm lo so)
  obtain ⟨a⟩ := D.toArcDiagram.nonempty_bracket_wireActOriented_coblOp_iso D.planar hO T lo so
    lo' so'
  obtain ⟨α⟩ := nonempty_coblOp_cob3lToOver R D.toArcDiagram D.planar
  obtain ⟨b⟩ := nonempty_komMapMat_complexOperation_iso
    (D.toArcDiagram.isSlotAdditive_coblOp D.planar)
    (isSlotAdditive_arcDiagramOverOp R D.toArcDiagram D.planar)
    (fun i => cob3lToOver R (ss i).length) (cob3lToOver R s.length) α
    fun i => bracket (T i) (lo' i) (so' i)
  rw [complexOverOp_eq, e, show (fun i => bracketOver R (T i) (lo' i) (so' i)) = _ from
    funext fun i => e (T i) (lo' i) (so' i)]
  exact ⟨(komMapMat (cob3lToOver R s.length)).mapIso a ≪≫ b⟩

end TangleDiagrams

end Export

end
