import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Cells
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.HomSpectrum
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Extension of maps into an injective symmetric spectrum

Let `E` be an injective symmetric spectrum, `X → Y` an injection of symmetric spectra and `K → L`
an injection of simplicial sets with a group action. Maps from `K` to the spectrum of maps from `Y`
to `E` and from `L` to that of maps from `X` to `E` that agree on `K` come from a map from `L` to
the spectrum of maps from `Y` to `E`, if one of the two injections is a weak equivalence.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.exists_extension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-! ### Partial morphisms -/

variable {X Y T E : SSet.SymmetricSpectrum.{u}}

variable (T E) in
/-- A partial morphism of symmetric spectra, as a relation. -/
structure PartialHom where
  /-- The graph. -/
  V : ∀ {n k}, (T.X n).obj k → (E.X n).obj k → Prop
  /-- The graph is closed under the simplicial operators. -/
  map : ∀ {n k k'} (θ : k ⟶ k') {s : (T.X n).obj k} {z : (E.X n).obj k}, V s z →
    V ((T.X n).map θ s) ((E.X n).map θ z)
  /-- The graph contains the base points. -/
  base : ∀ n k, V (pt T n k) (pt E n k)
  /-- The graph is closed under the permutations. -/
  act : ∀ {n k} (γ : Equiv.Perm (Fin n)) {s : (T.X n).obj k} {z : (E.X n).obj k}, V s z →
    V (mv γ s) (mv γ z)
  /-- The graph is closed under the structure maps. -/
  σ : ∀ {n k} (t : (Δ[1] : SSet.{u}).obj k) {s : (T.X n).obj k} {z : (E.X n).obj k}, V s z →
    V (st s t) (st z t)
  /-- The values are unique. -/
  unique : ∀ {n k} {s : (T.X n).obj k} {z z' : (E.X n).obj k}, V s z → V s z' → z = z'

namespace PartialHom

variable (P : PartialHom T E)

/-- The graph, simplex by simplex. -/
def elements : Elements.{u} where
  X n :=
    { obj k := {p : (T.X n).obj k × (E.X n).obj k // P.V p.1 p.2}
      map θ := TypeCat.ofHom fun p => ⟨((T.X n).map θ p.1.1, (E.X n).map θ p.1.2), P.map θ p.2⟩
      map_id k := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext
        (Functor.map_id_apply (T.X n) k p.1.1) (Functor.map_id_apply (E.X n) k p.1.2))
      map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext
        (Functor.map_comp_apply (T.X n) θ θ' p.1.1) (Functor.map_comp_apply (E.X n) θ θ' p.1.2)) }
  pt n k := ⟨(pt T n k, pt E n k), P.base n k⟩
  ac γ p := ⟨(mv γ p.1.1, mv γ p.1.2), P.act γ p.2⟩
  st p t := ⟨(st p.1.1 t, st p.1.2 t), P.σ t p.2⟩
  map_pt _ _ _ θ := Subtype.ext (Prod.ext (map_pt θ) (map_pt θ))
  map_ac _ _ _ θ γ p := Subtype.ext (Prod.ext (map_mv γ θ p.1.1) (map_mv γ θ p.1.2))
  map_st _ _ _ θ p t := Subtype.ext (Prod.ext (map_st θ p.1.1 t) (map_st θ p.1.2 t))
  ac_one _ _ p := Subtype.ext (Prod.ext (mv_refl p.1.1) (mv_refl p.1.2))
  ac_mul _ _ γ δ p := Subtype.ext (Prod.ext (mv_mv δ γ p.1.1).symm (mv_mv δ γ p.1.2).symm)
  ac_pt _ _ γ := Subtype.ext (Prod.ext (mv_pt γ) (mv_pt γ))
  st_pt _ _ t := Subtype.ext (Prod.ext (st_pt t) (st_pt t))
  st_boundary _ _ p _ ht := Subtype.ext (Prod.ext (st_boundary p.1.1 ht) (st_boundary p.1.2 ht))
  st_ac _ _ γ p t := Subtype.ext (Prod.ext (st_mv γ p.1.1 t) (st_mv γ p.1.2 t))
  st_st _ _ p s t := Subtype.ext (Prod.ext (st_st p.1.1 s t) (st_st p.1.2 s t))

/-- The graph projects to the source. -/
def fst : P.elements.spectrum ⟶ T :=
  homOf (fun _ _ p => p.1.1) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- The graph projects to the target. -/
def snd : P.elements.spectrum ⟶ E :=
  homOf (fun _ _ p => p.1.2) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- The projection to the source is injective. -/
instance mono_fst (n : ℕ) : Mono (Hom.app P.fst n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨⟨s, z⟩, hz⟩ ⟨⟨s', z'⟩, hz'⟩ h
  obtain rfl : s = s' := h
  exact Subtype.ext (Prod.ext rfl (P.unique hz hz'))

/-- A partial morphism to an injective spectrum whose domain includes by a weak equivalence
extends. -/
theorem exists_hom (hE : IsInjective E) (h : ∀ n, SSet.IsWeakEquivalence (Hom.app P.fst n)) :
    ∃ F : T ⟶ E, ∀ {n k} {s : (T.X n).obj k} {z : (E.X n).obj k}, P.V s z →
      (Hom.app F n).app k s = z := by
  obtain ⟨F, hF⟩ := hE P.fst (fun n => P.mono_fst n) h P.snd
  exact ⟨F, fun {n k s z} hz => app_eq (congrArg (fun f => Hom.app f n) hF) k ⟨(s, z), hz⟩⟩

end PartialHom

/-! ### Maps into a level of the spectrum of maps -/

variable {G : Type*} [Group G] {q m : ℕ} {ρ : G →* Equiv.Perm (Fin q)} {K L : SSet.{u}}
  {κ : G →* Aut K} {τ : G →* Aut L} {k k' : SimplexCategoryᵒᵖ}

/-- The value of a map into a level of the spectrum of maps. -/
def eval (f : L ⟶ (homSpectrum Y E).X q) (y : (Y.X m).obj k) (l : L.obj k) : (E.X (m + q)).obj k :=
  val (f.app k l) (𝟙 k) y

/-- The values are natural. -/
theorem map_eval (f : L ⟶ (homSpectrum Y E).X q) (θ : k ⟶ k') (y : (Y.X m).obj k) (l : L.obj k) :
    (E.X (m + q)).map θ (eval f y l) = eval f ((Y.X m).map θ y) (L.map θ l) := by
  refine (map_val _ _ θ y).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => val φ (𝟙 k') ((Y.X m).map θ y)) (map_app f θ l))
  refine Eq.trans ?_ (val_map _ θ (𝟙 k') _).symm
  rw [Category.id_comp, Category.comp_id]

/-- Maps with the same values are equal. -/
theorem eval_ext {f g : L ⟶ (homSpectrum Y E).X q}
    (h : ∀ (m : ℕ) k (y : (Y.X m).obj k) (l : L.obj k), eval f y l = eval g y l) : f = g := by
  have e (f : L ⟶ (homSpectrum Y E).X q) {m : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
      (y : (Y.X m).obj k') (l : L.obj k) : val (f.app k l) θ y = eval f y (L.map θ l) := by
    refine Eq.trans ?_ (congrArg (fun φ => val φ (𝟙 k') y) (map_app f θ l))
    refine Eq.trans ?_ (val_map _ θ (𝟙 k') _).symm
    rw [Category.comp_id]
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun l => val_ext
    fun m k' θ y => (e f θ y l).trans ((h m k' y _).trans (e g θ y l).symm))

/-- The value at a base point. -/
theorem eval_pt (f : L ⟶ (homSpectrum Y E).X q) (l : L.obj k) :
    eval f (pt Y m k) l = pt E (m + q) k :=
  val_base _ _

/-- The values are compatible with the structure maps. -/
theorem eval_st (f : L ⟶ (homSpectrum Y E).X q) (y : (Y.X m).obj k) (l : L.obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : eval f (st y t) l = mv (turn m q) (st (eval f y l) t) :=
  val_σ _ _ y t

/-- The values of an equivariant map. -/
theorem eval_act {f : L ⟶ (homSpectrum Y E).X q}
    (hf : ∀ g, (τ g).hom ≫ f = f ≫ ((homSpectrum Y E).act q (ρ g)).hom)
    (δ : Equiv.Perm (Fin m)) (g : G) (y : (Y.X m).obj k) (l : L.obj k) :
    eval f (mv δ y) ((τ g).hom.app k l) = mv (blk δ (ρ g)) (eval f y l) := by
  refine (congrArg (fun φ => val φ (𝟙 k) (mv δ y)) (app_eq (hf g) k l)).trans ?_
  refine (val_mv (f.app k l) (ρ g) (𝟙 k) (mv δ y)).trans ?_
  rw [val_act, mv_mv, blk_trans]
  rfl

/-! ### The extension -/

/-- The values prescribed on `X × L` and on `Y × K`. -/
def Prescribed (i : X ⟶ Y) (j : K ⟶ L) (f : K ⟶ (homSpectrum Y E).X q)
    (g : L ⟶ (homSpectrum X E).X q) (y : (Y.X m).obj k) (l : L.obj k) (z : (E.X (m + q)).obj k) :
    Prop :=
  (∃ x, (Hom.app i m).app k x = y ∧ eval g x l = z) ∨ ∃ a, j.app k a = l ∧ eval f y a = z

namespace Prescribed

variable {i : X ⟶ Y} {j : K ⟶ L} {f : K ⟶ (homSpectrum Y E).X q} {g : L ⟶ (homSpectrum X E).X q}

/-- The prescribed values are natural. -/
theorem map (θ : k ⟶ k') {y : (Y.X m).obj k} {l : L.obj k} {z : (E.X (m + q)).obj k}
    (h : Prescribed i j f g y l z) :
    Prescribed i j f g ((Y.X m).map θ y) (L.map θ l) ((E.X (m + q)).map θ z) := by
  obtain ⟨x, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ := h
  · exact .inl ⟨(X.X m).map θ x, (map_app (Hom.app i m) θ x).symm, (map_eval g θ x l).symm⟩
  · exact .inr ⟨K.map θ a, (map_app j θ a).symm, (map_eval f θ y a).symm⟩

/-- The prescribed values are compatible with the structure maps. -/
theorem st (t : (Δ[1] : SSet.{u}).obj k) {y : (Y.X m).obj k} {l : L.obj k}
    {z : (E.X (m + q)).obj k} (h : Prescribed i j f g y l z) :
    Prescribed i j f g (st y t) l (mv (turn m q) (SymmetricSmash.st z t)) := by
  obtain ⟨x, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ := h
  · exact .inl ⟨SymmetricSmash.st x t, hom_st i x t, eval_st g x l t⟩
  · exact .inr ⟨a, rfl, eval_st f y a t⟩

/-- The prescribed values are equivariant. -/
theorem act (hj : ∀ g, (κ g).hom ≫ j = j ≫ (τ g).hom)
    (hf : ∀ g, (κ g).hom ≫ f = f ≫ ((homSpectrum Y E).act q (ρ g)).hom)
    (hg : ∀ a, (τ a).hom ≫ g = g ≫ ((homSpectrum X E).act q (ρ a)).hom)
    (δ : Equiv.Perm (Fin m)) (a : G) {y : (Y.X m).obj k} {l : L.obj k} {z : (E.X (m + q)).obj k}
    (h : Prescribed i j f g y l z) :
    Prescribed i j f g (mv δ y) ((τ a).hom.app k l) (mv (blk δ (ρ a)) z) := by
  obtain ⟨x, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ := h
  · exact .inl ⟨mv δ x, hom_mv i δ x, eval_act hg δ a x l⟩
  · exact .inr ⟨(κ a).hom.app k b, app_eq (hj a) k b, eval_act hf δ a y b⟩

/-- The prescribed values are unique. -/
theorem unique [Mono j] (hi : ∀ m, Mono (Hom.app i m)) (h : f ≫ Hom.app (homRestrict i E) q = j ≫ g)
    {y : (Y.X m).obj k} {l : L.obj k} {z z' : (E.X (m + q)).obj k}
    (hz : Prescribed i j f g y l z) (hz' : Prescribed i j f g y l z') : z = z' := by
  have e (x : (X.X m).obj k) (a : K.obj k) :
      eval g x (j.app k a) = eval f ((Hom.app i m).app k x) a :=
    congrArg (fun φ => val φ (𝟙 k) x) (app_eq h k a).symm
  have := hi m
  obtain ⟨x, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ := hz
  · obtain ⟨x', hx, rfl⟩ | ⟨a, rfl, rfl⟩ := hz'
    · rw [injective_app (Hom.app i m) k hx]
    · exact e x a
  · obtain ⟨x, rfl, rfl⟩ | ⟨a', ha, rfl⟩ := hz'
    · exact (e x a).symm
    · rw [injective_app j k ha]

end Prescribed

/-- The graph of the prescribed values on the generating simplices. -/
def Graph (i : X ⟶ Y) (j : K ⟶ L) (f : K ⟶ (homSpectrum Y E).X q)
    (g : L ⟶ (homSpectrum X E).X q) {n : ℕ} (c : Semifree.Cell q Y L n k) (z : (E.X n).obj k) :
    Prop :=
  c.casesOn (z = pt E n k) fun _ e y l => ∃ w, Prescribed i j f g y l w ∧ mv e w = z

variable {i : X ⟶ Y} {j : K ⟶ L} {f : K ⟶ (homSpectrum Y E).X q} {g : L ⟶ (homSpectrum X E).X q}

/-- The graph of the prescribed values respects the identifications. -/
theorem graph_congr (hi : ∀ m, Mono (Hom.app i m))
    (hj : ∀ g, (κ g).hom ≫ j = j ≫ (τ g).hom)
    (hf : ∀ g, (κ g).hom ≫ f = f ≫ ((homSpectrum Y E).act q (ρ g)).hom)
    (hg : ∀ a, (τ a).hom ≫ g = g ≫ ((homSpectrum X E).act q (ρ a)).hom)
    {n : ℕ} {c c' : Semifree.Cell q Y L n k} (h : Semifree.Rel ρ Y τ n k c c') :
    Graph i j f g c = Graph i j f g c' := by
  funext z
  refine propext ?_
  cases h with
  | act m e δ a y l =>
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw.act hj hf hg δ a, mv_mv _ _ _⟩
    · rintro ⟨w, hw, rfl⟩
      have h' := hw.act hj hf hg δ⁻¹ a⁻¹
      have h₁ : mv δ⁻¹ (mv δ y) = y := mv_symm_mv δ y
      have h₂ : (τ a⁻¹).hom.app k ((τ a).hom.app k l) = l := by
        have := app_eq (congrArg Iso.hom (map_mul τ a⁻¹ a)) k l
        rw [inv_mul_cancel, map_one] at this
        exact this.symm
      have h₃ : blk δ⁻¹ (ρ a⁻¹) = (blk δ (ρ a)).symm := by
        refine Equiv.ext fun i => (blk δ (ρ a)).injective ?_
        rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, blk_trans, map_inv]
        refine congrArg (fun f => f i) ((congrArg₂ blk ?_ ?_).trans (blk_refl m q))
        · exact mul_inv_cancel δ
        · exact mul_inv_cancel (ρ a)
      rw [h₁, h₂, h₃] at h'
      refine ⟨_, h', ?_⟩
      rw [mv_mv, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  | base m e l =>
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩ | ⟨a, rfl, rfl⟩, rfl⟩
      · have := hi m
        obtain rfl := injective_app (Hom.app i m) k (hx.trans (hom_pt i m k).symm)
        exact (congrArg (mv e) (eval_pt g l)).trans (mv_pt e)
      · exact (congrArg (mv e) (eval_pt f a)).trans (mv_pt e)
    · rintro rfl
      exact ⟨_, .inl ⟨pt X m k, hom_pt i m k, rfl⟩, (congrArg (mv e) (eval_pt g l)).trans (mv_pt e)⟩

/-- The partial morphism given by the prescribed values. -/
def partialHom [Mono j] (hi : ∀ m, Mono (Hom.app i m)) (hj : ∀ g, (κ g).hom ≫ j = j ≫ (τ g).hom)
    (hf : ∀ g, (κ g).hom ≫ f = f ≫ ((homSpectrum Y E).act q (ρ g)).hom)
    (hg : ∀ a, (τ a).hom ≫ g = g ≫ ((homSpectrum X E).act q (ρ a)).hom)
    (h : f ≫ Hom.app (homRestrict i E) q = j ≫ g) :
    PartialHom (Semifree.spectrum ρ Y τ) E where
  V {_ _} s z := Quot.lift (Graph i j f g) (fun _ _ => graph_congr hi hj hf hg) s z
  map {n k k'} θ s z hz := by
    induction s using Quot.ind with | mk c =>
    cases c with
    | star =>
      obtain rfl : z = pt E n k := hz
      exact map_pt θ
    | el m e y l =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨_, hw.map θ, (map_mv e θ w).symm⟩
  base _ _ := rfl
  act {n k} γ s z hz := by
    induction s using Quot.ind with | mk c =>
    cases c with
    | star =>
      obtain rfl : z = pt E n k := hz
      exact mv_pt γ
    | el m e y l =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, hw, (mv_mv e γ w).symm⟩
  σ {n k} t s z hz := by
    induction s using Quot.ind with | mk c =>
    cases c with
    | star =>
      obtain rfl : z = pt E n k := hz
      exact st_pt t
    | el m e y l =>
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨_, hw.st t, ?_⟩
      rw [mv_mv, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
      exact (st_mv e w t).symm
  unique {n k} s z z' hz hz' := by
    induction s using Quot.ind with | mk c =>
    cases c with
    | star => exact Eq.trans (b := pt E n k) hz hz'.symm
    | el m e y l =>
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := hz'
      rw [hw.unique hi h hw']

/-- A bijection moves the simplices `e · (y, l)`. -/
theorem mv_cell {n n' : ℕ} (e : Fin n ≃ Fin n') (e' : Fin (m + q) ≃ Fin n) (y : (Y.X m).obj k)
    (l : L.obj k) : mv (X := Semifree.spectrum ρ Y τ) e (Semifree.cell ρ τ e' y l) =
      Semifree.cell ρ τ (e'.trans e) y l := by
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-- A morphism out of the smash product with a semifree spectrum, as a map into a level of a
spectrum of maps. -/
def adjunct (F : Semifree.spectrum ρ Y τ ⟶ E) : L ⟶ (homSpectrum Y E).X q :=
  mapOf (fun m k y l => (Hom.app F (m + q)).app k (Semifree.cell ρ τ (Equiv.refl _) y l))
    (fun m k k' θ y l => map_app (Hom.app F (m + q)) θ _)
    (fun m k l => (congrArg ((Hom.app F (m + q)).app k) (Quot.sound (.base m _ l))).trans
      (hom_pt F (m + q) k))
    (fun m k δ y l => by
      refine Eq.trans ?_ (hom_mv F (blk δ (Equiv.refl (Fin q))) _)
      exact congrArg ((Hom.app F (m + q)).app k) (Semifree.cell_mv _ δ y l))
    (fun m k y l t => by
      refine Eq.trans ?_ (congrArg (mv (turn m q)) (hom_st F _ t))
      refine Eq.trans ?_ (hom_mv F (turn m q) _)
      refine congrArg ((Hom.app F (m + 1 + q)).app k) ?_
      refine Eq.trans ?_ (mv_cell (turn m q) ((turn m q).symm.trans (up (Equiv.refl _)))
        (st y t) l).symm
      refine congrArg (fun e => Semifree.cell ρ τ e (st y t) l) ?_
      rw [up, blk_refl, Equiv.trans_refl, Equiv.symm_trans_self])

/-- The values of the adjoint map. -/
theorem eval_adjunct (F : Semifree.spectrum ρ Y τ ⟶ E) (y : (Y.X m).obj k) (l : L.obj k) :
    eval (adjunct F) y l = (Hom.app F (m + q)).app k (Semifree.cell ρ τ (Equiv.refl _) y l) :=
  congrArg (fun z => (Hom.app F (m + q)).app k (Semifree.cell ρ τ (Equiv.refl _) y z))
    (Functor.map_id_apply L k l)

/-- Maps into the spectra of maps to an injective spectrum extend. -/
theorem exists_extension (hE : IsInjective E) (hρ : Function.Injective ρ) [Mono j]
    (hi : ∀ m, Mono (Hom.app i m)) (hj : ∀ g, (κ g).hom ≫ j = j ≫ (τ g).hom)
    (hw : ∀ m, HigherCat.IsWeakEquivalence ((SSet.Subcomplex.range (Hom.app i m)).unionProd
      (SSet.Subcomplex.range j)).ι)
    (hf : ∀ g, (κ g).hom ≫ f = f ≫ ((homSpectrum Y E).act q (ρ g)).hom)
    (hg : ∀ a, (τ a).hom ≫ g = g ≫ ((homSpectrum X E).act q (ρ a)).hom)
    (h : f ≫ Hom.app (homRestrict i E) q = j ≫ g) :
    ∃ l : L ⟶ (homSpectrum Y E).X q,
      (∀ a, (τ a).hom ≫ l = l ≫ ((homSpectrum Y E).act q (ρ a)).hom) ∧ j ≫ l = f ∧
        l ≫ Hom.app (homRestrict i E) q = g := by
  let P := partialHom hi hj hf hg h
  have hP (n : ℕ) : SSet.IsWeakEquivalence (Hom.app P.fst n) := by
    let p : P.elements.X n ⟶ Semifree.level ρ Y τ n := Hom.app P.fst n
    have : Mono p := P.mono_fst n
    refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      (Semifree.isWeakEquivalence_of_cells hρ p _ hw
        (fun k => ⟨⟨(Semifree.star ρ τ Y n k, pt E n k), rfl⟩, rfl⟩) fun {m k} e y l => ?_)
    constructor
    · rintro ⟨⟨⟨s, z⟩, hz⟩, rfl⟩
      obtain ⟨w, ⟨x, hx, -⟩ | ⟨a, ha, -⟩, -⟩ := hz
      · exact (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (.inr ⟨x, hx⟩)
      · exact (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (.inl ⟨a, ha⟩)
    · intro hy
      have hv (w : (E.X (m + q)).obj k) (hw : Prescribed i j f g y l w) :
          ∃ x, p.app k x = Semifree.cell ρ τ e y l :=
        ⟨⟨(Semifree.cell ρ τ e y l, mv e w), w, hw, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ | ⟨x, hx⟩ := (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · exact hv _ (.inr ⟨a, ha, rfl⟩)
      · exact hv _ (.inl ⟨x, hx, rfl⟩)
  obtain ⟨F, hF⟩ := P.exists_hom hE hP
  have e {m k} (y : (Y.X m).obj k) (l : L.obj k) (z : (E.X (m + q)).obj k)
      (hz : Prescribed i j f g y l z) : eval (adjunct F) y l = z :=
    (eval_adjunct F y l).trans (hF ⟨z, hz, mv_refl z⟩)
  refine ⟨adjunct F, fun a => eval_ext fun m k y l => ?_, eval_ext fun m k y a => ?_,
    eval_ext fun m k x l => ?_⟩
  · change eval (adjunct F) y ((τ a).hom.app k l) = mv (blk (Equiv.refl (Fin m)) (ρ a))
      (eval (adjunct F) y l)
    rw [eval_adjunct, eval_adjunct]
    refine Eq.trans ?_ (hom_mv F _ _)
    refine congrArg ((Hom.app F (m + q)).app k) ?_
    have h := Semifree.cell_act (ρ := ρ) (τ := τ) (Equiv.refl _) (Equiv.refl (Fin m)) a y l
    rw [mv_refl] at h
    exact h.symm
  · exact e y (j.app k a) _ (.inr ⟨a, rfl, rfl⟩)
  · exact e ((Hom.app i m).app k x) l _ (.inl ⟨x, rfl, rfl⟩)

/-- The union for an injective weak equivalence in the first factor. -/
theorem isWeakEquivalence_unionProd_left {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : SSet.IsWeakEquivalence i) (T : L.Subcomplex) :
    HigherCat.IsWeakEquivalence ((SSet.Subcomplex.range i).unionProd T).ι :=
  HigherCat.IsWeakEquivalence.unionProd_ι (HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange i))
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat i).1 hi)) T

/-- Maps into the spectra of maps to an injective spectrum extend, without a group action. -/
theorem exists_extension_of_mono (hE : IsInjective E) [Mono j] (hi : ∀ m, Mono (Hom.app i m))
    (hw : ∀ m, HigherCat.IsWeakEquivalence ((SSet.Subcomplex.range (Hom.app i m)).unionProd
      (SSet.Subcomplex.range j)).ι) (h : f ≫ Hom.app (homRestrict i E) q = j ≫ g) :
    ∃ l : L ⟶ (homSpectrum Y E).X q, j ≫ l = f ∧ l ≫ Hom.app (homRestrict i E) q = g := by
  have e (Z : SSet.SymmetricSpectrum.{u}) {A : SSet.{u}} (a : A ⟶ Z.X q) (x : PUnit.{1}) :
      ((1 : PUnit.{1} →* Aut A) x).hom ≫ a =
        a ≫ (Z.act q ((1 : PUnit.{1} →* Equiv.Perm (Fin q)) x)).hom := by
    rw [MonoidHom.one_apply, MonoidHom.one_apply, map_one]
    exact (Category.id_comp a).trans (Category.comp_id a).symm
  obtain ⟨l, -, h₁, h₂⟩ := exists_extension (ρ := (1 : PUnit.{1} →* Equiv.Perm (Fin q)))
    (κ := 1) (τ := 1) hE (fun _ _ _ => rfl) hi
    (fun _ => (Category.id_comp j).trans (Category.comp_id j).symm) hw (e _ f) (e _ g) h
  exact ⟨l, h₁, h₂⟩

end ComplementaryLemmas.SymmetricSmash
