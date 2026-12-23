/-
Readings of composites with projections to one half plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.NumberedValues

/-!
# Readings into one half plane

A reading of the value at a morphism into one half plane that, at a numbering of the sources kept,
is an operation of the cocone at the whole disc is determined by the morphism and the numbering.
Renumberings in front keep this form; a splitting or forgetting in front of a kept source turns the
identity into the splitting or the unit, and in front of the others it does nothing.

## Main definitions

* `HalfPlane.numRead`: an operation at the whole disc, read at a numbering.
* `HalfPlane.IsNumRead`: a reading given by an operation at a numbering.

## Main results

* `IsNumRead.agree_of_subsingleton`, `IsNumRead.agree_two`: such readings at equal morphisms
  agree.
* `ValComparison.isNumRead_inert`, `isNumRead_pair_first`, `isNumRead_pair_succ`,
  `isNumRead_drop_first`, `isNumRead_drop_succ`: generators in front.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

/-- Composites of equal morphisms are equal. -/
theorem heq_comp_of_heq {C : Type*} [Category C] {a b c a' b' c' : C} (ha : a = a') (hb : b = b')
    (hc : c = c') {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc
  rw [eq_of_heq hf, eq_of_heq hg]

/-- An isomorphism and its inverse after a composite cancel. -/
theorem cancel_last {C : Type*} [Category C] {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ : C} (a : Z₀ ⟶ Z₁)
    (b : Z₁ ⟶ Z₂) (c : Z₂ ⟶ Z₃) (d : Z₃ ⟶ Z₄) (t : Z₅ ≅ Z₄) (r : Z₄ ⟶ Z₆) :
    (a ≫ b ≫ c ≫ d ≫ t.inv) ≫ t.hom ≫ r = a ≫ b ≫ c ≫ d ≫ r := by
  simp

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m r s : ℕ}
  {d : DiscEmbeddings orientation s} {Φ : (Fin s → A) → (Fin 1 → A)}

variable (ψ) in
/-- An operation at the whole disc, read at a numbering of the sources kept. -/
def numRead (op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)) {f : Mor m 1}
    (ν : Fin s ≃ Fibre f.index 0) (hd : numbered ν (f.2 0) = d) (x : Fin m → A) :
    ((Val σ m 1).obj ⟨f⟩).obj x 0 ⟶ Φ (fun i => x (ν i).1) 0 :=
  (numIso σ ν x).hom ≫ (σ.value.cast hd rfl).hom ≫ op _ ≫
    (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _

/-- Operations read at corresponding numberings of equal morphisms are equal. -/
theorem numRead_congr (op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X))
    {f f' : Mor m 1} (h : f = f') {ν : Fin s ≃ Fibre f.index 0}
    {ν' : Fin s ≃ Fibre f'.index 0} (hν : ∀ i, (ν i).1 = (ν' i).1)
    (hd : numbered ν (f.2 0) = d) (hd' : numbered ν' (f'.2 0) = d) (x : Fin m → A) :
    HEq (numRead ψ op ν hd x) (numRead ψ op ν' hd' x) := by
  subst h
  obtain rfl : ν = ν' := Equiv.ext fun i => Subtype.ext (hν i)
  rfl

/-- A cast in front of an operation read at a numbering. -/
theorem cast_numRead (op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X))
    {f : Mor l 1} {g : Mor m 1} (μ : Fin s ≃ Fibre f.index 0) (ν : Fin s ≃ Fibre g.index 0)
    (x : Fin l → A) (y : Fin m → A) (hfg : numbered μ (f.2 0) = numbered ν (g.2 0))
    (hX : (fun i => x (μ i).1) = fun i => y (ν i).1) (hd : numbered ν (g.2 0) = d) :
    HEq (((numIso σ μ x).hom ≫ (σ.value.cast hfg hX).hom ≫ (numIso σ ν y).inv) ≫
      numRead ψ op ν hd y) (numRead ψ op μ (hfg.trans hd) x) := by
  have key : ∀ {e e' : DiscEmbeddings orientation s} {X Y : Fin s → A} (he : e = e') (hY : X = Y)
      (he' : e' = d) {Z : A} (u : Z ⟶ σ.value.obj e X),
      HEq (u ≫ (σ.value.cast he hY).hom ≫ (σ.value.cast he' rfl).hom ≫ op Y ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _)
        (u ≫ (σ.value.cast (he.trans he') rfl).hom ≫ op X ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) := by
    intro e e' X Y he hY he' Z u
    subst he hY
    refine heq_of_eq (congrArg (u ≫ ·) ?_)
    simp [DiscValue.cast]
  refine HEq.trans (heq_of_eq ?_) (key hfg hX hd (numIso σ μ x).hom)
  simp only [numRead, Category.assoc, Iso.inv_hom_id_assoc]

/-- A reading given by an operation at a numbering. -/
def IsNumRead {f : Mor m 1} {L : (Fin m → A) ⥤ (Fin 1 → A)} (a : (Val σ m 1).obj ⟨f⟩ ≅ L)
    (op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X))
    (ν : Fin s ≃ Fibre f.index 0) : Prop :=
  ∃ hd : numbered ν (f.2 0) = d, ∀ x, L.obj x 0 = Φ (fun i => x (ν i).1) 0 ∧
    HEq (a.hom.app x 0) (numRead ψ op ν hd x)

/-- The identity at the whole disc. -/
abbrev idOp (σ : DiscCocone k A A orientation) (X : Fin 1 → A) :
    σ.value.obj whole X ⟶ σ.value.obj whole (id X) :=
  𝟙 _

/-- The splitting of the whole disc. -/
abbrev pairOp (σ : DiscCocone k A A orientation) (X : Fin 2 → A) :
    σ.value.obj ((DiscConfiguration.pair 0).precomp whole) X ⟶
      σ.value.obj whole ((DiscTuple.merge A 0).obj X) :=
  (DiscValue.fuseAt σ.fuse whole X).hom

/-- The forgetting of the whole disc. -/
abbrev emptyOp (σ : DiscCocone k A A orientation) (X : Fin 0 → A) :
    σ.value.obj ((DiscConfiguration.drop 0).precomp whole) X ⟶
      σ.value.obj whole ((DiscTuple.addUnit A 0).obj X) :=
  (DiscValue.unitAt σ.unit whole X).hom

variable {op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)}

/-- Readings given by one operation at corresponding numberings of equal morphisms agree. -/
theorem IsNumRead.agree {f f' : Mor m 1} {L L' : (Fin m → A) ⥤ (Fin 1 → A)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {a' : (Val σ m 1).obj ⟨f'⟩ ≅ L'}
    {ν : Fin s ≃ Fibre f.index 0} {ν' : Fin s ≃ Fibre f'.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (ha' : IsNumRead (ψ := ψ) a' op ν') (h : f = f')
    (hν : ∀ i, (ν i).1 = (ν' i).1) (x : Fin m → A) :
    L.obj x 0 = L'.obj x 0 ∧ HEq (a.hom.app x 0) (a'.hom.app x 0) := by
  obtain ⟨hd, hx⟩ := ha
  obtain ⟨hd', hx'⟩ := ha'
  exact ⟨(hx x).1.trans ((congrArg (fun X => Φ X 0) (funext fun i => congrArg x (hν i))).trans
      (hx' x).1.symm),
    (hx x).2.trans ((numRead_congr op h hν hd hd' x).trans (hx' x).2.symm)⟩

/-- With at most one source kept, readings given by one operation at equal morphisms agree. -/
theorem IsNumRead.agree_of_subsingleton [Subsingleton (Fin s)] {f f' : Mor m 1}
    {L L' : (Fin m → A) ⥤ (Fin 1 → A)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {a' : (Val σ m 1).obj ⟨f'⟩ ≅ L'}
    {ν : Fin s ≃ Fibre f.index 0} {ν' : Fin s ≃ Fibre f'.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (ha' : IsNumRead (ψ := ψ) a' op ν') (h : f = f')
    (x : Fin m → A) : L.obj x 0 = L'.obj x 0 ∧ HEq (a.hom.app x 0) (a'.hom.app x 0) := by
  refine ha.agree ha' h (fun i => ?_) x
  subst h
  exact congrArg Subtype.val ((ν'.apply_symm_apply (ν i)).symm.trans
    (congrArg ν' (Subsingleton.elim _ _)))

/-- With two sources kept, readings by one operation at equal morphisms agree when the first
sources do. -/
theorem IsNumRead.agree_two {d : DiscEmbeddings orientation 2}
    {Φ : (Fin 2 → A) → (Fin 1 → A)}
    {op : ∀ X : Fin 2 → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)} {f f' : Mor m 1}
    {L L' : (Fin m → A) ⥤ (Fin 1 → A)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {a' : (Val σ m 1).obj ⟨f'⟩ ≅ L'}
    {ν : Fin 2 ≃ Fibre f.index 0} {ν' : Fin 2 ≃ Fibre f'.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (ha' : IsNumRead (ψ := ψ) a' op ν') (h : f = f')
    (h₀ : (ν 0).1 = (ν' 0).1) (x : Fin m → A) :
    L.obj x 0 = L'.obj x 0 ∧ HEq (a.hom.app x 0) (a'.hom.app x 0) := by
  refine ha.agree ha' h (fun i => ?_) x
  subst h
  have e : ν 0 = ν' 0 := Subtype.ext h₀
  fin_cases i
  · exact h₀
  · refine congrArg Subtype.val ?_
    rcases hj : ν'.symm (ν 1) with ⟨_ | _ | j, hj'⟩
    · exact absurd (ν.injective ((ν'.symm_apply_eq.1 hj).trans e.symm)) (by decide)
    · exact ν'.symm_apply_eq.1 hj
    · omega

/-- Composing with a value at equal morphisms. -/
theorem IsNumRead.of_heq {f : Mor m 1} {g : Mor r 1} {L : (Fin m → A) ⥤ (Fin 1 → A)}
    {M : (Fin r → A) ⥤ (Fin 1 → A)} {F : (Fin m → A) ⥤ (Fin r → A)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {b : (Val σ r 1).obj ⟨g⟩ ≅ M}
    {ν : Fin s ≃ Fibre f.index 0} (hd : numbered ν (f.2 0) = d)
    {μ : Fin s ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b op μ) (hL : L = F ⋙ M)
    (hX : ∀ x, (fun i => F.obj x (μ i).1) = fun i => x (ν i).1)
    (t : ∀ x, ((Val σ m 1).obj ⟨f⟩).obj x 0 ⟶ ((Val σ r 1).obj ⟨g⟩).obj (F.obj x) 0)
    (ha : ∀ x, HEq (a.hom.app x 0) (t x ≫ b.hom.app (F.obj x) 0))
    (ht : ∀ hd' x, HEq (t x ≫ numRead ψ op μ hd' (F.obj x)) (numRead ψ op ν hd x)) :
    IsNumRead (ψ := ψ) a op ν := by
  obtain ⟨hd', hx⟩ := hb
  refine ⟨hd, fun x => ⟨?_, ?_⟩⟩
  · subst hL
    exact (hx (F.obj x)).1.trans (congrArg (fun X => Φ X 0) (hX x))
  · exact ((ha x).trans (heq_comp_of_heq rfl rfl (hx _).1 HEq.rfl (hx _).2)).trans (ht hd' x)

/-- A reading with the same components at an equal morphism. -/
theorem IsNumRead.congr {f g : Mor m 1} (e : f = g) {L M : (Fin m → A) ⥤ (Fin 1 → A)}
    {a : (Val σ m 1).obj ⟨g⟩ ≅ M} {ν : Fin s ≃ Fibre g.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (b : (Val σ m 1).obj ⟨f⟩ ≅ L)
    (hL : ∀ x, L.obj x 0 = M.obj x 0) (hb : ∀ x, HEq (b.hom.app x 0) (a.hom.app x 0)) :
    ∃ ν' : Fin s ≃ Fibre f.index 0, (∀ i, (ν' i).1 = (ν i).1) ∧
      IsNumRead (ψ := ψ) b op ν' := by
  subst e
  obtain ⟨hd, hx⟩ := ha
  exact ⟨ν, fun _ => rfl, hd, fun x => ⟨(hL x).trans (hx x).1, (hb x).trans (hx x).2⟩⟩

/-- A reading with the components of an operation at a numbering is given by it. -/
theorem IsNumRead.intro {f : Mor m 1} {L : (Fin m → A) ⥤ (Fin 1 → A)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {ν : Fin s ≃ Fibre f.index 0} (hd : numbered ν (f.2 0) = d)
    (hL : ∀ x, L.obj x 0 = Φ (fun i => x (ν i).1) 0)
    (ha : ∀ x, HEq (a.hom.app x 0) (numRead ψ op ν hd x)) : IsNumRead (ψ := ψ) a op ν :=
  ⟨hd, fun x => ⟨hL x, ha x⟩⟩

/-- The source kept for a target of a renumbering. -/
theorem source_eq (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {a : Fin l} {j : Fin m}
    (ha : q a = some j) : source q h j = a :=
  ((h j).choose_spec.2 a ha).symm

/-- The sources kept by a renumbering followed by a morphism, numbered as those of the latter. -/
def inertNumbering (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {g : Mor m 1}
    (ν : Fin s ≃ Fibre g.index 0) : Fin s ≃ Fibre ((Mor.inert q h).comp g).index 0 :=
  ν.trans (inertEquiv q h g.index 0).symm

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- A renumbering in front. -/
theorem isNumRead_inert (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {g : Mor m 1}
    {M : (Fin m → A) ⥤ (Fin 1 → A)} {b : (Val σ m 1).obj ⟨g⟩ ≅ M}
    {ν : Fin s ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b op ν) :
    IsNumRead (ψ := ψ) (V.readComp (inertAt σ ψ q h) b) op (inertNumbering q h ν) := by
  have hq : ∀ i, q (inertNumbering q h ν i).1 = some (ν i).1 := fun i =>
    (h (ν i).1).choose_spec.1
  refine .of_heq ((numbered_inert q h _ ν hq).trans hb.choose) hb rfl (fun x => rfl)
    (fun x => ((inertIso σ q h).hom.app ⟨g⟩).app x 0)
    (fun x => heq_of_eq (congrFun (V.readComp_inertAt q h b x) 0)) fun hd' x => ?_
  rw [inertIso_num σ q h _ ν hq x]
  exact cast_numRead op _ ν x _ _ _ hd'

/-- A splitting in front of a kept source that is not the first. -/
theorem isNumRead_pair_succ {g : Mor (r + 1) 1} (h₀ : ¬g.index 0 = some 0)
    {M : (Fin (r + 1) → A) ⥤ (Fin 1 → A)} {b : (Val σ (r + 1) 1).obj ⟨g⟩ ≅ M}
    {ν : Fin s ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b op ν) :
    IsNumRead (ψ := ψ) (V.readComp (mergeAt σ ψ r) b) op
      (ν.trans (pairEquiv r g.index 0 h₀).symm) := by
  have hX : ∀ x : Fin (r + 2) → A, (fun i => (DiscTuple.merge A r).obj x (ν i).1) =
      fun i => x (ν.trans (pairEquiv r g.index 0 h₀).symm i).1 := fun x => funext fun i => by
    show (Fin.cons (x 0 ⊗ x 1) (fun j => x j.succ.succ) : Fin (r + 1) → A) (ν i).1 =
      x (ν i).1.succ
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
      (show (ν i).1 ≠ 0 from fun e => h₀ (e ▸ (ν i).2))
    rw [← hj, Fin.cons_succ]
  have hfg : numbered (ν.trans (pairEquiv r g.index 0 h₀).symm)
      (((pairMor r).comp g).2 0) = numbered ν (g.2 0) := by
    obtain ⟨q, G⟩ := g
    show numbered _ (compAt (pairMor r) q 0 G) = _
    rw [compAt_pair_of_ne r q 0 h₀ G]
    refine Emb.ext' fun i z => ?_
    exact congrArg (fun w => (G 0).1 (w, z)) ((pairEquiv r q 0 h₀).apply_symm_apply (ν i))
  refine .of_heq (hfg.trans hb.choose) hb rfl hX
    (fun x => ((pairIso σ r).hom.app ⟨g⟩).app x 0)
    (fun x => heq_of_eq (congrFun (V.readComp_mergeAt b x) 0)) fun hd' x => ?_
  rw [pairIso_num_of_ne σ h₀ (ν.trans (pairEquiv r g.index 0 h₀).symm) ν (fun _ => rfl) x hfg
    (hX x).symm]
  exact cast_numRead op _ ν x _ _ _ hd'

/-- A splitting in front of the only source kept. -/
theorem isNumRead_pair_first {g : Mor (r + 1) 1} (h₀ : g.index 0 = some 0)
    (μ : Fin 0 ≃ {j : Fin r // g.index j.succ = some 0})
    {M : (Fin (r + 1) → A) ⥤ (Fin 1 → A)} {b : (Val σ (r + 1) 1).obj ⟨g⟩ ≅ M}
    {ν : Fin 1 ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b (idOp σ) ν) :
    IsNumRead (ψ := ψ) (V.readComp (mergeAt σ ψ r) b) (pairOp σ)
      (pairNumbering r g.index 0 h₀ μ) := by
  obtain rfl : ν = firstNumbering r g.index 0 h₀ μ := Equiv.ext fun i => Subtype.ext <| by
    have h := congrArg Subtype.val ((firstNumbering r g.index 0 h₀ μ).apply_symm_apply (ν i))
    rwa [Subsingleton.elim (α := Fin 1) ((firstNumbering r g.index 0 h₀ μ).symm (ν i)) i,
      eq_comm] at h
  obtain ⟨hd, hx⟩ := hb
  have hd' : numbered (pairNumbering r g.index 0 h₀ μ) (((pairMor r).comp g).2 0) =
      (DiscConfiguration.pair 0).precomp whole :=
    (compAt_pair r g.index 0 h₀ μ g.2).trans (congrArg _ hd)
  refine .intro hd' (fun x => (hx _).1.trans ?_) fun x => ?_
  · rfl
  refine ((heq_of_eq (congrFun (V.readComp_mergeAt b x) 0)).trans
    (heq_comp_of_heq rfl rfl (hx _).1 HEq.rfl (hx _).2)).trans ?_
  show HEq (((pairIso σ r).hom.app ⟨g⟩).app x 0 ≫ _) _
  rw [pairIso_num σ h₀ μ x]
  have key : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole)
      {c : DiscEmbeddings orientation 2}
      (hc : c = (DiscConfiguration.pair 0).precomp e)
      (hc' : c = (DiscConfiguration.pair 0).precomp whole) (X : Fin 2 → A) {Y : Fin 1 → A}
      (hY : (DiscTuple.merge A 0).obj X = Y) {Z : A} (u : Z ⟶ σ.value.obj c X),
      HEq (u ≫ (σ.value.cast hc rfl).hom ≫ (DiscValue.fuseAt σ.fuse e X).hom ≫
          (σ.value.cast rfl hY).hom ≫ (σ.value.cast he rfl).hom ≫ idOp σ Y ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _)
        (u ≫ (σ.value.cast hc' rfl).hom ≫ pairOp σ X ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) := by
    intro e he c hc hc' X Y hY Z u
    subst he hY
    refine heq_of_eq (congrArg (u ≫ ·) ?_)
    simp [DiscValue.cast]
  refine HEq.trans (heq_of_eq ?_) (key hd (compAt_pair r g.index 0 h₀ μ g.2) hd' _
    (pairLabel_eq r g.index 0 h₀ μ x)
    (numIso σ (f := (pairMor r).comp g) (pairNumbering r g.index 0 h₀ μ) x).hom)
  exact cancel_last _ _ _ _ _ _

/-- A forgetting in front of a kept source that is not the first. -/
theorem isNumRead_drop_succ {g : Mor (r + 1) 1} (h₀ : ¬g.index 0 = some 0)
    {M : (Fin (r + 1) → A) ⥤ (Fin 1 → A)} {b : (Val σ (r + 1) 1).obj ⟨g⟩ ≅ M}
    {ν : Fin s ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b op ν) :
    IsNumRead (ψ := ψ) (V.readComp (dropAt σ ψ r) b) op
      (ν.trans (dropEquiv r g.index 0 h₀).symm) := by
  have hi : ∀ i, ((ν.trans (dropEquiv r g.index 0 h₀).symm) i).1.succ = (ν i).1 := fun i =>
    congrArg Subtype.val ((dropEquiv r g.index 0 h₀).apply_symm_apply (ν i))
  have hX : ∀ x : Fin r → A, (fun i => (DiscTuple.addUnit A r).obj x (ν i).1) =
      fun i => x (ν.trans (dropEquiv r g.index 0 h₀).symm i).1 := fun x => funext fun i => by
    show (Fin.cons (𝟙_ A) x : Fin (r + 1) → A) (ν i).1 = _
    rw [← hi i, Fin.cons_succ]
  have hfg : numbered (ν.trans (dropEquiv r g.index 0 h₀).symm)
      (((dropMor r).comp g).2 0) = numbered ν (g.2 0) := by
    obtain ⟨q, G⟩ := g
    show numbered _ (compAt (dropMor r) q 0 G) = _
    rw [compAt_drop_of_ne r q 0 h₀ G]
    refine Emb.ext' fun i z => ?_
    exact congrArg (fun w => (G 0).1 (w, z)) ((dropEquiv r q 0 h₀).apply_symm_apply (ν i))
  refine .of_heq (hfg.trans hb.choose) hb rfl hX
    (fun x => ((dropIso σ r).hom.app ⟨g⟩).app x 0)
    (fun x => heq_of_eq (congrFun (V.readComp_dropAt b x) 0)) fun hd' x => ?_
  have e : ((dropIso σ r).hom.app ⟨g⟩).app x 0 = (numIso σ _ x).hom ≫
      (σ.value.cast hfg (hX x).symm).hom ≫ (numIso σ ν _).inv := by
    obtain ⟨q, G⟩ := g
    rw [dropIso_hom_app, dropCell_neg σ r q 0 h₀ G x]
    exact reindex_num σ (dropEquiv r q 0 h₀) _ ν
      (fun i => (dropEquiv r q 0 h₀).apply_symm_apply (ν i)) _ _
  rw [e]
  exact cast_numRead op _ ν x _ _ _ hd'

/-- A forgetting in front of the only source kept. -/
theorem isNumRead_drop_first {g : Mor (r + 1) 1} (h₀ : g.index 0 = some 0)
    (μ : Fin 0 ≃ {j : Fin r // g.index j.succ = some 0})
    {M : (Fin (r + 1) → A) ⥤ (Fin 1 → A)} {b : (Val σ (r + 1) 1).obj ⟨g⟩ ≅ M}
    {ν : Fin 1 ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b (idOp σ) ν) :
    IsNumRead (ψ := ψ) (V.readComp (dropAt σ ψ r) b) (emptyOp σ)
      (dropNumbering r g.index 0 μ) := by
  obtain rfl : ν = firstNumbering r g.index 0 h₀ μ := Equiv.ext fun i => Subtype.ext <| by
    have h := congrArg Subtype.val ((firstNumbering r g.index 0 h₀ μ).apply_symm_apply (ν i))
    rwa [Subsingleton.elim (α := Fin 1) ((firstNumbering r g.index 0 h₀ μ).symm (ν i)) i,
      eq_comm] at h
  obtain ⟨hd, hx⟩ := hb
  have hd' : numbered (dropNumbering r g.index 0 μ) (((dropMor r).comp g).2 0) =
      (DiscConfiguration.drop 0).precomp whole :=
    (compAt_drop r g.index 0 h₀ μ g.2).trans (congrArg _ hd)
  refine .intro hd' (fun x => (hx _).1.trans ?_) fun x => ?_
  · rfl
  refine ((heq_of_eq (congrFun (V.readComp_dropAt b x) 0)).trans
    (heq_comp_of_heq rfl rfl (hx _).1 HEq.rfl (hx _).2)).trans ?_
  show HEq (((dropIso σ r).hom.app ⟨g⟩).app x 0 ≫ _) _
  rw [dropIso_num σ h₀ μ x]
  have key : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole)
      {c : DiscEmbeddings orientation 0}
      (hc : c = (DiscConfiguration.drop 0).precomp e)
      (hc' : c = (DiscConfiguration.drop 0).precomp whole) (X : Fin 0 → A) {Y : Fin 1 → A}
      (hY : (DiscTuple.addUnit A 0).obj X = Y) {Z : A} (u : Z ⟶ σ.value.obj c X),
      HEq (u ≫ (σ.value.cast hc rfl).hom ≫ (DiscValue.unitAt σ.unit e X).hom ≫
          (σ.value.cast rfl hY).hom ≫ (σ.value.cast he rfl).hom ≫ idOp σ Y ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _)
        (u ≫ (σ.value.cast hc' rfl).hom ≫ emptyOp σ X ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) := by
    intro e he c hc hc' X Y hY Z u
    subst he hY
    refine heq_of_eq (congrArg (u ≫ ·) ?_)
    simp [DiscValue.cast]
    erw [Category.id_comp]
    rfl
  refine HEq.trans (heq_of_eq ?_) (key hd (compAt_drop r g.index 0 h₀ μ g.2) hd' _
    (dropLabel_eq r g.index 0 h₀ μ x)
    (numIso σ (f := (dropMor r).comp g) (dropNumbering r g.index 0 μ) x).hom)
  exact cancel_last _ _ _ _ _ _

end ValComparison

variable (σ ψ) in
/-- A renumbering keeps the only source. -/
theorem isNumRead_inertAt (q : Fin l → Option (Fin 1)) (h : Mor.IsInert q) :
    ∃ ν : Fin 1 ≃ Fibre (Mor.inert q h).index 0,
      IsNumRead (ψ := ψ) (inertAt σ ψ q h) (idOp σ) ν := by
  let ν : Fin 1 ≃ Fibre (Mor.inert q h).index 0 := @Equiv.ofUnique _ _ _ (h.unique 0)
  have hd : numbered ν ((Mor.inert q h).2 0) = whole := Emb.ext' fun i z => rfl
  have hX : ∀ x : Fin l → A, (fun i => x (ν i).1) = (inertLabel q h).obj x := fun x =>
    funext fun i => congrArg x (by obtain rfl := Subsingleton.elim i 0; rfl)
  refine ⟨ν, hd, fun x => ⟨(congrFun (hX x) 0).symm, ?_⟩⟩
  rw [inertAt_num σ ψ q h ν x hd (hX x)]
  have key : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole) {X Y : Fin 1 → A} (hY : X = Y)
      {Z : A} (u : Z ⟶ σ.value.obj e X),
      HEq (u ≫ (σ.value.cast he hY).hom ≫ (σ.value.cast rfl (eq_update_zero Y)).hom ≫
          ψ.hom.app _)
        (u ≫ (σ.value.cast he rfl).hom ≫ idOp σ X ≫
          (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) := by
    intro e he X Y hY Z u
    subst he hY
    exact heq_of_eq (congrArg (u ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  exact key hd (hX x) _

/-- A reading with the components of the splitting at the whole disc is given by it. -/
theorem isNumRead_of_fuse {a : (Val σ (0 + 2) (0 + 1)).obj ⟨pairMor 0⟩ ≅ DiscTuple.merge A 0}
    (ha : ∀ x : Fin 2 → A,
      (a.hom.app x 0 : ((Val σ 2 1).obj ⟨pairMor 0⟩).obj x 0 ⟶ x 0 ⊗ x 1) =
        (topIso σ (isTotal_ofConfig (DiscConfiguration.pair 0)) x).hom ≫
          (σ.value.cast (topDiscs_ofConfig _) rfl).hom ≫
          (DiscValue.fuseAt σ.fuse whole x).hom ≫
          (σ.value.cast rfl (eq_update_zero ((DiscTuple.merge A 0).obj x))).hom ≫
          ψ.hom.app (x 0 ⊗ x 1)) :
    IsNumRead (ψ := ψ) a (pairOp σ)
      (totalNumbering (isTotal_ofConfig (DiscConfiguration.pair 0))) :=
  ⟨topDiscs_ofConfig _, fun x => ⟨rfl, heq_of_eq (ha x)⟩⟩

/-- A reading with the components of the forgetting at the whole disc is given by it. -/
theorem isNumRead_of_unit {a : (Val σ 0 (0 + 1)).obj ⟨dropMor 0⟩ ≅ DiscTuple.addUnit A 0}
    (ha : ∀ x : Fin 0 → A,
      (a.hom.app x 0 : ((Val σ 0 1).obj ⟨dropMor 0⟩).obj x 0 ⟶ 𝟙_ A) =
        (topIso σ (isTotal_ofConfig (DiscConfiguration.drop 0)) x).hom ≫
          (σ.value.cast (topDiscs_ofConfig _) rfl).hom ≫
          (DiscValue.unitAt σ.unit whole x).hom ≫
          (σ.value.cast rfl (eq_update_zero ((DiscTuple.addUnit A 0).obj x))).hom ≫
          ψ.hom.app (𝟙_ A)) :
    IsNumRead (ψ := ψ) a (emptyOp σ)
      (totalNumbering (isTotal_ofConfig (DiscConfiguration.drop 0))) :=
  ⟨topDiscs_ofConfig _, fun x => ⟨rfl, heq_of_eq (ha x)⟩⟩

variable (σ ψ) in
/-- The multiplication is the splitting. -/
theorem isNumRead_mergeAt :
    IsNumRead (ψ := ψ) (mergeAt σ ψ 0) (pairOp σ)
      (totalNumbering (isTotal_ofConfig (DiscConfiguration.pair 0))) :=
  isNumRead_of_fuse (mergeAt_top σ ψ)

variable (σ ψ) in
/-- The unit is the forgetting. -/
theorem isNumRead_dropAt :
    IsNumRead (ψ := ψ) (dropAt σ ψ 0) (emptyOp σ)
      (totalNumbering (isTotal_ofConfig (DiscConfiguration.drop 0))) :=
  isNumRead_of_unit (dropAt_top σ ψ)

end FactorizationHomology.Bridge.HalfPlane

end
