import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Universal
import Mathlib.Logic.Equiv.Basic

/-!
# Multilinear families in the targets of universal multilinear maps

Given universal multilinear maps over `f : Y ⟶ X`, one for each of several blocks of variables, a
multilinear family of sections in all the variables factors uniquely through the values of the
maps.  The extension from the values to all tuples of sections is made one block at a time.

## Main results

* `Scheme.ComplexMultilinearMap.existsUnique_factor`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X Y : Scheme.{u}}

theorem GradedSection.restrict_restrict {K : CochainComplex X.Modules ℤ} {U V W : X.Opens}
    (h : U ≤ V) (h' : V ≤ W) (x : GradedSection K W) :
    (x.restrict (homOfLE h')).restrict (homOfLE h) = x.restrict (homOfLE (h.trans h')) :=
  Sigma.ext rfl (heq_of_eq (Modules.res_res h' h x.2))

theorem GradedSection.restrict_refl {K : CochainComplex X.Modules ℤ} {U : X.Opens}
    (h : U ≤ U) (x : GradedSection K U) : x.restrict (homOfLE h) = x :=
  Sigma.ext rfl (heq_of_eq (Modules.res_self x.2))

/-- The restriction of a tuple of homogeneous sections. -/
def restrictTuple {κ : Type} {M : κ → CochainComplex X.Modules ℤ} {U V : X.Opens} (h : U ≤ V)
    (y : ∀ j, GradedSection (M j) V) : ∀ j, GradedSection (M j) U :=
  fun j => (y j).restrict (homOfLE h)

theorem restrictTuple_restrictTuple {κ : Type} {M : κ → CochainComplex X.Modules ℤ}
    {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (y : ∀ j, GradedSection (M j) W) :
    restrictTuple h (restrictTuple h' y) = restrictTuple (h.trans h') y :=
  funext fun _ => GradedSection.restrict_restrict h h' _

theorem restrictTuple_refl {κ : Type} {M : κ → CochainComplex X.Modules ℤ} {U : X.Opens}
    (h : U ≤ U) (y : ∀ j, GradedSection (M j) U) : restrictTuple h y = y :=
  funext fun _ => GradedSection.restrict_refl h _

theorem restrictTuple_update {κ : Type} [DecidableEq κ] {M : κ → CochainComplex X.Modules ℤ}
    {U V : X.Opens} (h : U ≤ V) (y : ∀ j, GradedSection (M j) V) (j : κ)
    (t : GradedSection (M j) V) :
    restrictTuple h (Function.update y j t) =
      Function.update (restrictTuple h y) j (t.restrict (homOfLE h)) := by
  funext i
  exact Function.apply_update (fun k (s : GradedSection (M k) V) => s.restrict (homOfLE h)) y j t i

/-- The preimage of a finite intersection of opens contains an open inside all the preimages. -/
theorem le_preimage_finsetInf (f : Y ⟶ X) {κ : Type} (s : Finset κ) (U : κ → X.Opens)
    {V : Y.Opens} (h : ∀ j ∈ s, V ≤ f ⁻¹ᵁ U j) : V ≤ f ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction with
  | empty => exact fun _ _ => trivial
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    exact fun x hx => ⟨h a (Finset.mem_insert_self a s) hx,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hx⟩

namespace ComplexMultilinearMap

variable {f : Y ⟶ X} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)]
  {K : ι → CochainComplex X.Modules ℤ} {M : κ → CochainComplex Y.Modules ℤ}
  (e : (Σ j, σ j) ≃ ι)

/-- A tuple in all the variables from tuples in the blocks. -/
def flatten {U : X.Opens} (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U) :
    ∀ i, GradedSection (K i) U :=
  e.piCongrLeft (fun i => GradedSection (K i) U) fun p => ξ p.1 p.2

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [∀ j, Fintype (σ j)]
  [∀ j, LinearOrder (σ j)] in
theorem flatten_apply {U : X.Opens} (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U) (j : κ)
    (a : σ j) : flatten e ξ (e ⟨j, a⟩) = ξ j a :=
  Equiv.piCongrLeft_apply_apply (P := fun i => GradedSection (K i) U) e (fun p => ξ p.1 p.2) ⟨j, a⟩

omit [Fintype ι] [Fintype κ] [∀ j, Fintype (σ j)] in
theorem flatten_update {U : X.Opens} (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U) (j : κ)
    (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U) (a : σ j) (w : GradedSection (K (e ⟨j, a⟩)) U) :
    flatten e (Function.update ξ j (Function.update z a w)) =
      Function.update (flatten e (Function.update ξ j z)) (e ⟨j, a⟩) w := by
  funext i
  obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective i
  rw [flatten_apply]
  rcases eq_or_ne k j with rfl | hk
  · rcases eq_or_ne b a with rfl | hb
    · simp
    · have hne : (⟨k, b⟩ : Σ j, σ j) ≠ ⟨k, a⟩ := fun h => hb (eq_of_heq (Sigma.ext_iff.1 h).2)
      rw [Function.update_of_ne (e.injective.ne hne), flatten_apply]
      simp [Function.update_of_ne hb]
  · have hne : (⟨k, b⟩ : Σ j, σ j) ≠ ⟨j, a⟩ := fun h => hk (Sigma.ext_iff.1 h).1
    rw [Function.update_of_ne (e.injective.ne hne), flatten_apply]
    simp [Function.update_of_ne hk]

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [∀ j, Fintype (σ j)]
  [∀ j, LinearOrder (σ j)] in
theorem flatten_restrict {U V : X.Opens} (h : U ≤ V)
    (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) V) :
    restrictTuple h (flatten e ξ) = flatten e fun j => restrictTuple h (ξ j) := by
  funext i
  obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective i
  rw [flatten_apply, restrictTuple, flatten_apply]
  rfl

variable (u : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))

/-- A homogeneous section is a symbol if it is the restriction of a value of the block's map. -/
def IsSymbol (j : κ) {V : Y.Opens} (t : GradedSection (M j) V) : Prop :=
  ∃ (U : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U),
    ((u j).out U z).restrict (homOfLE h) = t

variable {e u}

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
theorem IsSymbol.restrict {j : κ} {V W : Y.Opens} {t : GradedSection (M j) V}
    (ht : IsSymbol e u j t) (h : W ≤ V) : IsSymbol e u j (t.restrict (homOfLE h)) := by
  obtain ⟨U, hU, z, rfl⟩ := ht
  exact ⟨U, h.trans hU, z, (GradedSection.restrict_restrict h hU _).symm⟩

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- The value of the block's map in the degree of the variables is a symbol. -/
theorem mk_res_app {j : κ} {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U) {p : ℤ} (hp : ∑ a, (z a).1 = p) :
    ((u j).out U z).restrict (homOfLE h) =
      ⟨p, ((M j).X p).res h ((u j).app U z p)⟩ := by
  rw [out_eq (u j) U z hp]
  rfl

variable (e u)

/-- A partial extension: values on the tuples whose entries outside `s` are symbols. -/
structure IsPartial (n : ℤ) {G : Y.Modules} (φ : DegreeMultilinearMap f K G n) (s : Finset κ)
    (ψ : ∀ V : Y.Opens, (∀ j, GradedSection (M j) V) → Γ(G, V)) : Prop where
  value : ∀ U ξ, ψ (f ⁻¹ᵁ U) (fun j => (u j).out U (ξ j)) = φ.app U (flatten e ξ)
  res : ∀ V y, (∀ j ∉ s, IsSymbol e u j (y j)) → ∀ W (h : W ≤ V),
    G.res h (ψ V y) = ψ W (restrictTuple h y)
  degree : ∀ V y, (∀ j ∉ s, IsSymbol e u j (y j)) → ∑ j, (y j).1 ≠ n → ψ V y = 0
  add : ∀ i ∈ s, ∀ V y, (∀ j ∉ s, IsSymbol e u j (y j)) → ∀ p (v w : Γ((M i).X p, V)),
    ψ V (Function.update y i ⟨p, v + w⟩) =
      ψ V (Function.update y i ⟨p, v⟩) + ψ V (Function.update y i ⟨p, w⟩)
  smul : ∀ i ∈ s, ∀ V y, (∀ j ∉ s, IsSymbol e u j (y j)) → ∀ p (r : Γ(Y, V))
    (v : Γ((M i).X p, V)),
    ψ V (Function.update y i ⟨p, r • v⟩) = r • ψ V (Function.update y i ⟨p, v⟩)
  add_symbol : ∀ i ∉ s, ∀ V y, (∀ j ∉ s, j ≠ i → IsSymbol e u j (y j)) →
    ∀ U (h : V ≤ f ⁻¹ᵁ U) z a m (v w : Γ((K (e ⟨i, a⟩)).X m, U)) p,
    ∑ b, (Function.update z a (⟨m, v + w⟩ : GradedSection (K (e ⟨i, a⟩)) U) b).1 = p →
      ψ V (Function.update y i ⟨p, ((M i).X p).res h
          ((u i).app U (Function.update z a ⟨m, v + w⟩) p)⟩) =
        ψ V (Function.update y i ⟨p, ((M i).X p).res h
          ((u i).app U (Function.update z a ⟨m, v⟩) p)⟩) +
        ψ V (Function.update y i ⟨p, ((M i).X p).res h
          ((u i).app U (Function.update z a ⟨m, w⟩) p)⟩)
  smul_symbol : ∀ i ∉ s, ∀ V y, (∀ j ∉ s, j ≠ i → IsSymbol e u j (y j)) →
    ∀ U (h : V ≤ f ⁻¹ᵁ U) z a m (r : Γ(X, U)) (v : Γ((K (e ⟨i, a⟩)).X m, U)) p,
    ∑ b, (Function.update z a (⟨m, r • v⟩ : GradedSection (K (e ⟨i, a⟩)) U) b).1 = p →
      ψ V (Function.update y i ⟨p, ((M i).X p).res h
          ((u i).app U (Function.update z a ⟨m, r • v⟩) p)⟩) =
        f.appLE U V h r • ψ V (Function.update y i ⟨p, ((M i).X p).res h
          ((u i).app U (Function.update z a ⟨m, v⟩) p)⟩)

variable {e u}

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- Changing the degree of one variable in the degree. -/
theorem sum_update {j : κ} {U : X.Opens} (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U) (a : σ j)
    (m : ℤ) (v v' : Γ((K (e ⟨j, a⟩)).X m, U)) :
    ∑ b, (Function.update z a (⟨m, v⟩ : GradedSection (K (e ⟨j, a⟩)) U) b).1 =
      ∑ b, (Function.update z a (⟨m, v'⟩ : GradedSection (K (e ⟨j, a⟩)) U) b).1 :=
  Finset.sum_congr rfl fun b _ => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Function.update_of_ne hb]

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
/-- Symbols have a common open of definition. -/
theorem exists_common {V : Y.Opens} {y : ∀ j, GradedSection (M j) V}
    (hy : ∀ j, IsSymbol e u j (y j)) :
    ∃ (U : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U),
      restrictTuple h (fun j => (u j).out U (ξ j)) = y := by
  choose U hU z hz using hy
  refine ⟨Finset.univ.inf U, le_preimage_finsetInf f _ U fun j _ => hU j,
    fun j => restrictTuple (Finset.inf_le (Finset.mem_univ j)) (z j), funext fun j => ?_⟩
  refine Eq.trans ?_ (hz j)
  have hn : (u j).out (Finset.univ.inf U) (restrictTuple (Finset.inf_le (Finset.mem_univ j)) (z j)) =
      ((u j).out (U j) (z j)).restrict (homOfLE (f.preimage_mono (Finset.inf_le (Finset.mem_univ j)))) :=
    Sigma.ext rfl (heq_of_eq ((u j).naturality (homOfLE (Finset.inf_le (Finset.mem_univ j))) _ _).symm)
  exact (congrArg (fun t : GradedSection (M j) _ => t.restrict (homOfLE _)) hn).trans
    (GradedSection.restrict_restrict _ _ _)

variable {n : ℤ} {G : Y.Modules} {φ : DegreeMultilinearMap f K G n}
  (hu : ∀ j, (u j).IsUniversal)
include hu

omit [Fintype κ] in
/-- The value of a family depends on one block only through the value of the block's map. -/
theorem res_app_eq_of_slot {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U) (j : κ)
    (z z' : ∀ a, GradedSection (K (e ⟨j, a⟩)) U)
    (hz : ((u j).out U z).restrict (homOfLE h) = ((u j).out U z').restrict (homOfLE h)) :
    G.res h (φ.app U (flatten e (Function.update ξ j z))) =
      G.res h (φ.app U (flatten e (Function.update ξ j z'))) := by
  let Φ : ∀ (U' : X.Opens) (W : Y.Opens), W ≤ V → W ≤ f ⁻¹ᵁ U' →
      (∀ a, GradedSection (K (e ⟨j, a⟩)) U') → Γ(G, W) := fun U' W hV hU z =>
    G.res (show W ≤ f ⁻¹ᵁ (U ⊓ U') from fun x hx => ⟨h (hV hx), hU hx⟩)
      (φ.app (U ⊓ U') (flatten e (Function.update (fun k => restrictTuple inf_le_left (ξ k)) j
        (restrictTuple inf_le_right z))))
  have hΦ : ∀ z, Φ U V le_rfl h z = G.res h (φ.app U (flatten e (Function.update ξ j z))) := by
    intro z
    have e₁ : flatten e (Function.update (fun k => restrictTuple (inf_le_left : U ⊓ U ≤ U) (ξ k)) j
        (restrictTuple inf_le_right z)) =
        restrictTuple inf_le_left (flatten e (Function.update ξ j z)) := by
      rw [flatten_restrict]
      refine congrArg (flatten e) (funext fun k => ?_)
      exact (Function.apply_update (fun k (t : ∀ a, GradedSection (K (e ⟨k, a⟩)) U) =>
        restrictTuple (inf_le_left : U ⊓ U ≤ U) t) ξ j z k).symm
    change G.res _ (φ.app _ _) = _
    rw [e₁, show φ.app (U ⊓ U) (restrictTuple inf_le_left _) = _ from
      (φ.naturality inf_le_left _).symm, res_res]
  obtain ⟨b, hb⟩ := (hu j).exists_linearOn (V := V) (n := ∑ a, (z a).1) (G := G) Φ
    (fun _ _ _ _ _ _ _ _ => res_res _ _ _)
    (fun U₁ U₂ W hV h' hU x _ => by
      change G.res _ (φ.app _ _) = G.res _ (φ.app _ _)
      rw [← res_res (M := G) (f.preimage_mono (inf_le_inf_left U h'))
        (show W ≤ f ⁻¹ᵁ (U ⊓ U₂) from fun x hx => ⟨h (hV hx), hU hx⟩), φ.naturality (inf_le_inf_left U h')]
      refine congrArg (G.res _) (congrArg (φ.app _) ?_)
      refine Eq.trans ?_ (flatten_restrict e (inf_le_inf_left U h') _).symm
      refine congrArg (flatten e) (funext fun k => ?_)
      refine Eq.trans ?_ (Function.apply_update (fun k (t : ∀ a, GradedSection (K (e ⟨k, a⟩)) _) =>
        restrictTuple (inf_le_inf_left U h') t) _ j _ k).symm
      congr 1
      · exact funext fun k => (restrictTuple_restrictTuple _ _ _).symm
      · exact (restrictTuple_restrictTuple _ _ _).trans (restrictTuple_restrictTuple _ _ _).symm)
    (fun U' W hV hU x a m v w _ => by
      change G.res _ (φ.app _ _) = G.res _ (φ.app _ _) + G.res _ (φ.app _ _)
      simp only [restrictTuple_update, flatten_update]
      rw [show (GradedSection.restrict (homOfLE (inf_le_right : U ⊓ U' ≤ U')) (⟨m, v + w⟩ : GradedSection (K (e ⟨j, a⟩)) U')) = ⟨m, ((K (e ⟨j, a⟩)).X m).res inf_le_right v +
          ((K (e ⟨j, a⟩)).X m).res inf_le_right w⟩ from Sigma.ext rfl (heq_of_eq (_root_.map_add _ v w)),
        φ.map_add]
      exact _root_.map_add _ _ _)
    (fun U' W hV hU x a m r v _ => by
      change G.res _ (φ.app _ _) = _ • G.res _ (φ.app _ _)
      simp only [restrictTuple_update, flatten_update]
      rw [show (GradedSection.restrict (homOfLE (inf_le_right : U ⊓ U' ≤ U')) (⟨m, r • v⟩ : GradedSection (K (e ⟨j, a⟩)) U')) = ⟨m, X.presheaf.map (homOfLE inf_le_right).op r •
          ((K (e ⟨j, a⟩)).X m).res inf_le_right v⟩ from Sigma.ext rfl (heq_of_eq (res_smul _ r v)),
        φ.map_smul, res_smul]
      congr 1
      simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE,
        Category.assoc, Scheme.Hom.naturality_assoc, ← Functor.map_comp]
      rfl)
  have hsum : ∑ a, (z' a).1 = ∑ a, (z a).1 := (congrArg Sigma.fst hz).symm
  have h₁ := hb U V le_rfl h z rfl
  have h₂ := hb U V le_rfl h z' hsum
  rw [mk_res_app h z rfl, mk_res_app h z' hsum] at hz
  rw [← hΦ, ← hΦ, ← h₁, ← h₂, eq_of_heq (Sigma.mk.inj hz).2]

/-- The value of a family depends on the blocks only through the values of their maps. -/
theorem res_app_eq {U U' : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ f ⁻¹ᵁ U')
    (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U) (ξ' : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U')
    (hξ : restrictTuple h (fun j => (u j).out U (ξ j)) =
      restrictTuple h' (fun j => (u j).out U' (ξ' j))) :
    G.res h (φ.app U (flatten e ξ)) = G.res h' (φ.app U' (flatten e ξ')) := by
  let U'' := U ⊓ U'
  have h'' : V ≤ f ⁻¹ᵁ U'' := fun x hx => ⟨h hx, h' hx⟩
  let η := fun j => restrictTuple (inf_le_left : U'' ≤ U) (ξ j)
  let η' := fun j => restrictTuple (inf_le_right : U'' ≤ U') (ξ' j)
  have hout : ∀ {U₁ U₂ : X.Opens} (h₁₂ : U₁ ≤ U₂) (hV : V ≤ f ⁻¹ᵁ U₁) (j : κ)
      (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U₂),
      ((u j).out U₁ (restrictTuple h₁₂ z)).restrict (homOfLE hV) =
        ((u j).out U₂ z).restrict (homOfLE (hV.trans (f.preimage_mono h₁₂))) := by
    intro U₁ U₂ h₁₂ hV j z
    have hn : (u j).out U₁ (restrictTuple h₁₂ z) =
        ((u j).out U₂ z).restrict (homOfLE (f.preimage_mono h₁₂)) :=
      Sigma.ext rfl (heq_of_eq ((u j).naturality (homOfLE h₁₂) _ _).symm)
    rw [hn]
    exact GradedSection.restrict_restrict _ _ _
  have hη : ∀ j, ((u j).out U'' (η j)).restrict (homOfLE h'') =
      ((u j).out U'' (η' j)).restrict (homOfLE h'') := fun j =>
    (hout _ h'' j (ξ j)).trans ((congrFun hξ j).trans (hout _ h'' j (ξ' j)).symm)
  have key : ∀ s : Finset κ, G.res h'' (φ.app U'' (flatten e (s.piecewise η' η))) =
      G.res h'' (φ.app U'' (flatten e η)) := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]
    | @insert j s hj ih =>
      rw [← ih, Finset.piecewise_insert]
      conv_rhs => rw [← Function.update_eq_self j (s.piecewise η' η)]
      refine res_app_eq_of_slot hu h'' _ j _ _ ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
      exact (hη j).symm
  have h₁ := key Finset.univ
  rw [Finset.piecewise_univ] at h₁
  have e₁ : φ.app U'' (flatten e η) = G.res (f.preimage_mono inf_le_left) (φ.app U (flatten e ξ)) :=
    ((congrArg (φ.app U'') (flatten_restrict e _ _)).symm.trans (φ.naturality _ _).symm)
  have e₂ : φ.app U'' (flatten e η') =
      G.res (f.preimage_mono inf_le_right) (φ.app U' (flatten e ξ')) :=
    ((congrArg (φ.app U'') (flatten_restrict e _ _)).symm.trans (φ.naturality _ _).symm)
  rw [e₁, e₂, res_res, res_res] at h₁
  exact h₁.symm

/-- The values on tuples of symbols. -/
theorem exists_isPartial_empty : ∃ ψ, IsPartial e u n φ ∅ ψ := by
  classical
  let ψ : ∀ V : Y.Opens, (∀ j, GradedSection (M j) V) → Γ(G, V) := fun V y =>
    if hy : ∀ j, IsSymbol e u j (y j) then
      G.res (exists_common hy).choose_spec.choose
        (φ.app (exists_common hy).choose
          (flatten e (exists_common hy).choose_spec.choose_spec.choose))
    else 0
  have hψ : ∀ (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) ξ,
      ψ V (restrictTuple h fun j => (u j).out U (ξ j)) = G.res h (φ.app U (flatten e ξ)) := by
    intro U V h ξ
    have hy : ∀ j, IsSymbol e u j (restrictTuple h (fun j => (u j).out U (ξ j)) j) :=
      fun j => ⟨U, h, ξ j, rfl⟩
    simp only [ψ, dif_pos hy]
    exact res_app_eq hu _ _ _ _ (exists_common hy).choose_spec.choose_spec.choose_spec
  have hψ' : ∀ V y, (∀ j, IsSymbol e u j (y j)) → ∃ (U : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (ξ : _),
      y = restrictTuple h (fun j => (u j).out U (ξ j)) ∧
      ψ V y = G.res h (φ.app U (flatten e ξ)) := by
    intro V y hy
    obtain ⟨U, h, ξ, hξ⟩ := exists_common hy
    exact ⟨U, h, ξ, hξ.symm, hξ ▸ hψ U V h ξ⟩
  have hsum : ∀ {U : X.Opens} (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U),
      ∑ i, (flatten e ξ i).1 = ∑ j, ∑ a, (ξ j a).1 := by
    intro U ξ
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    simp only [flatten_apply]
  -- the symbol of one block, with the other blocks over a common open
  have slot : ∀ (i : κ) (V : Y.Opens) (y : ∀ j, GradedSection (M j) V),
      (∀ j, j ≠ i → IsSymbol e u j (y j)) → ∀ (U : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
      (z : ∀ a, GradedSection (K (e ⟨i, a⟩)) U), ∃ (U' : X.Opens) (hle : U' ≤ U)
        (h' : V ≤ f ⁻¹ᵁ U') (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U'),
      ∀ z' : ∀ a, GradedSection (K (e ⟨i, a⟩)) U, ∀ p, ∑ a, (z' a).1 = p →
        ψ V (Function.update y i ⟨p, ((M i).X p).res h ((u i).app U z' p)⟩) =
          G.res h' (φ.app U' (flatten e (Function.update ξ i (restrictTuple hle z')))) := by
    intro i V y hy U h z
    have hy' : ∀ j, IsSymbol e u j
        (Function.update y i (((u i).out U z).restrict (homOfLE h)) j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact ⟨U, h, z, rfl⟩
      · rw [Function.update_of_ne hj]; exact hy j hj
    obtain ⟨U₀, h₀, ξ, hξ⟩ := exists_common hy'
    refine ⟨U₀ ⊓ U, inf_le_right, fun x hx => ⟨h₀ hx, h hx⟩,
      fun j => restrictTuple inf_le_left (ξ j), fun z' p hp => ?_⟩
    refine Eq.trans (congrArg (ψ V) ?_) (hψ _ V _ _)
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      simp only [restrictTuple, Function.update_self]
      rw [← mk_res_app h z' hp]
      have hn : (u j).out (U₀ ⊓ U) (restrictTuple (inf_le_right : U₀ ⊓ U ≤ U) z') =
          ((u j).out U z').restrict (homOfLE (f.preimage_mono inf_le_right)) :=
        Sigma.ext rfl (heq_of_eq ((u j).naturality (homOfLE inf_le_right) _ _).symm)
      exact Eq.trans (GradedSection.restrict_restrict _ _ _).symm
        (congrArg (fun t : GradedSection (M j) _ => t.restrict (homOfLE _)) hn).symm
    · rw [Function.update_of_ne hj]
      simp only [restrictTuple, Function.update_of_ne hj]
      have hj' := congrFun hξ j
      rw [Function.update_of_ne hj] at hj'
      rw [← hj']
      have hn : (u j).out (U₀ ⊓ U) (restrictTuple (inf_le_left : U₀ ⊓ U ≤ U₀) (ξ j)) =
          ((u j).out U₀ (ξ j)).restrict (homOfLE (f.preimage_mono inf_le_left)) :=
        Sigma.ext rfl (heq_of_eq ((u j).naturality (homOfLE inf_le_left) _ _).symm)
      exact Eq.trans (GradedSection.restrict_restrict _ _ _).symm
        (congrArg (fun t : GradedSection (M j) _ => t.restrict (homOfLE _)) hn).symm
  refine ⟨ψ, ⟨fun U ξ => ?_, fun V y hy W h => ?_, fun V y hy hdeg => ?_,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd hi (Finset.notMem_empty i),
    fun i _ V y hy U h z a m v w p hp => ?_, fun i _ V y hy U h z a m r v p hp => ?_⟩⟩
  · refine Eq.trans ?_ ((hψ U _ le_rfl ξ).trans (res_self _))
    rw [restrictTuple_refl]
  · obtain ⟨U, hU, ξ, rfl, he⟩ := hψ' V y fun j => hy j (Finset.notMem_empty j)
    rw [he, res_res, restrictTuple_restrictTuple, hψ]
  · obtain ⟨U, hU, ξ, rfl, he⟩ := hψ' V y fun j => hy j (Finset.notMem_empty j)
    rw [he, φ.app_eq_zero U _ (by rw [hsum]; exact hdeg)]
    exact map_zero _
  · obtain ⟨U', hle, h', ξ, H⟩ := slot i V y (fun j hj => hy j (Finset.notMem_empty j) hj) U h
      (Function.update z a ⟨m, v + w⟩)
    rw [H _ p hp, H _ p ((sum_update z a m _ _).trans hp), H _ p ((sum_update z a m _ _).trans hp)]
    simp only [restrictTuple_update, flatten_update]
    rw [show (GradedSection.restrict (homOfLE (hle)) (⟨m, v + w⟩ : GradedSection (K (e ⟨i, a⟩)) U)) =
      ⟨m, ((K (e ⟨i, a⟩)).X m).res hle v + ((K (e ⟨i, a⟩)).X m).res hle w⟩ from
        Sigma.ext rfl (heq_of_eq (_root_.map_add _ v w)), φ.map_add]
    exact _root_.map_add _ _ _
  · obtain ⟨U', hle, h', ξ, H⟩ := slot i V y (fun j hj => hy j (Finset.notMem_empty j) hj) U h
      (Function.update z a ⟨m, r • v⟩)
    rw [H _ p hp, H _ p ((sum_update z a m _ _).trans hp)]
    simp only [restrictTuple_update, flatten_update]
    rw [show (GradedSection.restrict (homOfLE (hle)) (⟨m, r • v⟩ : GradedSection (K (e ⟨i, a⟩)) U)) =
      ⟨m, X.presheaf.map (homOfLE hle).op r • ((K (e ⟨i, a⟩)).X m).res hle v⟩ from
        Sigma.ext rfl (heq_of_eq (res_smul _ r v)), φ.map_smul, res_smul]
    congr 1
    simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE, Category.assoc,
      Scheme.Hom.naturality_assoc, ← Functor.map_comp]
    rfl

/-- One more block. -/
theorem exists_isPartial_insert {s : Finset κ} {j : κ} (hj : j ∉ s)
    {ψ : ∀ V : Y.Opens, (∀ j, GradedSection (M j) V) → Γ(G, V)}
    (hψ : IsPartial e u n φ s ψ) : ∃ ψ', IsPartial e u n φ (insert j s) ψ' := by
  classical
  let Dom : ∀ V : Y.Opens, (∀ k, GradedSection (M k) V) → Prop := fun V y =>
    ∀ k ∉ insert j s, IsSymbol e u k (y k)
  let IsSlot : ∀ (V : Y.Opens), (∀ k, GradedSection (M k) V) → ∀ p : ℤ,
      LinearOn V ((M j).X p) G → Prop := fun V y p b =>
    ∀ (U : X.Opens) (W : Y.Opens) (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U)
      (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U), ∑ a, (z a).1 = p →
        b.app W hV (((M j).X p).res hU ((u j).app U z p)) =
          ψ W (Function.update (restrictTuple hV y) j ⟨p, ((M j).X p).res hU ((u j).app U z p)⟩)
  have hdom : ∀ V y, Dom V y → ∀ (W : Y.Opens) (hV : W ≤ V) (t : GradedSection (M j) W),
      IsSymbol e u j t → ∀ k ∉ s, IsSymbol e u k (Function.update (restrictTuple hV y) j t k) := by
    intro V y hy W hV t ht k hk
    rcases eq_or_ne k j with rfl | hkj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hkj]
      exact (hy k (by simp [hk, hkj])).restrict hV
  have hdom' : ∀ V y, Dom V y → ∀ (W : Y.Opens) (hV : W ≤ V), ∀ k ∉ s, k ≠ j →
      IsSymbol e u k (restrictTuple hV y k) := fun V y hy W hV k hk hkj =>
    (hy k (by simp [hk, hkj])).restrict hV
  have hsymb : ∀ {U : X.Opens} {W : Y.Opens} (hU : W ≤ f ⁻¹ᵁ U)
      (z : ∀ a, GradedSection (K (e ⟨j, a⟩)) U) {p : ℤ}, ∑ a, (z a).1 = p →
      IsSymbol e u j (⟨p, ((M j).X p).res hU ((u j).app U z p)⟩ : GradedSection (M j) W) :=
    fun hU z _ hp => ⟨_, hU, z, mk_res_app hU z hp⟩
  have hex : ∀ V y, Dom V y → ∀ p, ∃ b, IsSlot V y p b := fun V y hy p =>
    (hu j).exists_linearOn (fun U W hV hU z =>
      ψ W (Function.update (restrictTuple hV y) j ⟨p, ((M j).X p).res hU ((u j).app U z p)⟩))
      (fun U W W' hV hU h z hz => by
        rw [hψ.res W _ (hdom V y hy W hV _ (hsymb hU z hz)) W' h, restrictTuple_update,
          restrictTuple_restrictTuple]
        exact congrArg (ψ W') (congrArg (Function.update _ j)
          (Sigma.ext rfl (heq_of_eq (res_res _ _ _)))))
      (fun U U' W hV h hU z hz => by
        refine congrArg (ψ W) (congrArg (Function.update _ j) (Sigma.ext rfl (heq_of_eq ?_)))
        exact (congrArg (((M j).X p).res hU) ((u j).naturality (homOfLE h) z p).symm).trans
          (res_res _ _ _))
      (fun U W hV hU z a m v w hz =>
        hψ.add_symbol j hj W _ (hdom' V y hy W hV) U hU z a m v w p hz)
      (fun U W hV hU z a m r v hz =>
        hψ.smul_symbol j hj W _ (hdom' V y hy W hV) U hU z a m r v p hz)
  let ψ' : ∀ V : Y.Opens, (∀ k, GradedSection (M k) V) → Γ(G, V) := fun V y =>
    if hy : Dom V y then (hex V y hy (y j).1).choose.app V le_rfl (y j).2 else 0
  have hval : ∀ V y, Dom V y → ∀ b, IsSlot V y (y j).1 b → ψ' V y = b.app V le_rfl (y j).2 := by
    intro V y hy b hb
    simp only [ψ', dif_pos hy]
    exact (hu j).linearOn_ext (fun U W hV hU z hz =>
      ((hex V y hy (y j).1).choose_spec U W hV hU z hz).trans (hb U W hV hU z hz).symm) V le_rfl _
  have hold : ∀ V y, (∀ k ∉ s, IsSymbol e u k (y k)) → ψ' V y = ψ V y := by
    intro V y hy
    have hy' : Dom V y := fun k hk => hy k fun h => hk (Finset.mem_insert_of_mem h)
    obtain ⟨b, hb⟩ := hex V y hy' (y j).1
    rw [hval V y hy' b hb]
    obtain ⟨U, hU, z, hz⟩ := hy j hj
    have hp : ∑ a, (z a).1 = (y j).1 := congrArg Sigma.fst hz
    rw [mk_res_app hU z hp] at hz
    rw [← eq_of_heq (Sigma.ext_iff.1 hz).2, hb U V le_rfl hU z hp, restrictTuple_refl]
    exact congrArg (ψ V) (Function.update_eq_iff.2 ⟨hz, fun _ _ => rfl⟩)
  have hsame : ∀ V y p (t : Γ((M j).X p, V)) b, IsSlot V y p b →
      IsSlot V (Function.update y j ⟨p, t⟩) p b := fun V y p t b hb U W hV hU z hz => by
    rw [hb U W hV hU z hz, restrictTuple_update, Function.update_idem]
  have hDomUpdate : ∀ V y, Dom V y → ∀ k ∈ insert j s, ∀ t, Dom V (Function.update y k t) :=
    fun V y hy k hk t l hl => by
      rw [Function.update_of_ne (a := l) (fun h : l = k => hl (h.symm ▸ hk))]
      exact hy l hl
  have hcomm : ∀ {W : Y.Opens} (y : ∀ k, GradedSection (M k) W) (i : κ), i ≠ j →
      ∀ (t : GradedSection (M i) W) (t' : GradedSection (M j) W),
        Function.update (Function.update y i t) j t' =
          Function.update (Function.update y j t') i t := fun y i hi t t' =>
    Function.update_comm hi t t' y
  refine ⟨ψ', ⟨fun U ξ => ?_, fun V y hy W h => ?_, fun V y hy hdeg => ?_,
    fun i hi V y hy p v w => ?_, fun i hi V y hy p r v => ?_,
    fun i hi V y hy U h z a m v w p hp => ?_, fun i hi V y hy U h z a m r v p hp => ?_⟩⟩
  · rw [hold _ _ fun k _ => ⟨U, le_rfl, ξ k, GradedSection.restrict_refl _ _⟩, hψ.value]
  · obtain ⟨b, hb⟩ := hex V y hy (y j).1
    obtain ⟨b', hb'⟩ := hex W (restrictTuple h y) (fun k hk => (hy k hk).restrict h) (y j).1
    rw [hval V y hy b hb, hval W (restrictTuple h y) (fun k hk => (hy k hk).restrict h) b' hb',
      ← b.app_res le_rfl h]
    let b'' : LinearOn W ((M j).X (y j).1) G :=
      { app := fun W' hW' => b.app W' (hW'.trans h)
        app_res := fun hW' h' t => b.app_res (hW'.trans h) h' t
        app_smul := fun W' hW' r t => b.app_smul W' (hW'.trans h) r t }
    exact (hu j).linearOn_ext (a := b'') (b := b') (fun U W' hV hU z hz =>
      (hb U W' (hV.trans h) hU z hz).trans (by
        rw [hb' U W' hV hU z hz, restrictTuple_restrictTuple])) W le_rfl _
  · obtain ⟨b, hb⟩ := hex V y hy (y j).1
    rw [hval V y hy b hb]
    refine (hu j).linearOn_ext (a := b) (b := LinearOn.smul 0 b) (fun U W hV hU z hz => ?_) V le_rfl _
      |>.trans ?_
    · rw [LinearOn.smul_app, map_zero, zero_smul, hb U W hV hU z hz]
      refine hψ.degree W _ (hdom V y hy W hV _ (hsymb hU z hz)) ?_
      refine fun hs => hdeg (Eq.trans ?_ hs)
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self]
      · rw [Function.update_of_ne hk]; rfl
    · rw [LinearOn.smul_app, map_zero, zero_smul]
  · rcases eq_or_ne i j with rfl | hij
    · obtain ⟨b, hb⟩ := hex V y hy p
      have H : ∀ t : Γ((M i).X p, V),
          ψ' V (Function.update y i ⟨p, t⟩) = b.app V le_rfl t := fun t => by
        have := hval V _ (hDomUpdate V y hy i hi ⟨p, t⟩)
        rw [Function.update_self] at this
        exact this b (hsame V y p t b hb)
      rw [H, H, H, _root_.map_add]
    · have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hij
      have H : ∀ t, ∀ b, IsSlot V (Function.update y i ⟨p, t⟩) (y j).1 b →
          ψ' V (Function.update y i ⟨p, t⟩) = b.app V le_rfl (y j).2 := fun t b hb => by
        have := hval V _ (hDomUpdate V y hy i hi ⟨p, t⟩)
        rw [Function.update_of_ne hij.symm] at this
        exact this b hb
      obtain ⟨b₁, hb₁⟩ := hex V _ (hDomUpdate V y hy i hi ⟨p, v⟩) (y j).1
      obtain ⟨b₂, hb₂⟩ := hex V _ (hDomUpdate V y hy i hi ⟨p, w⟩) (y j).1
      rw [H v b₁ hb₁, H w b₂ hb₂, H (v + w) (b₁ + b₂) fun U W hV hU z hz => ?_, LinearOn.add_app]
      rw [LinearOn.add_app, hb₁ U W hV hU z hz, hb₂ U W hV hU z hz, restrictTuple_update,
        restrictTuple_update, restrictTuple_update, hcomm _ i hij, hcomm _ i hij, hcomm _ i hij,
        show GradedSection.restrict (homOfLE hV) (⟨p, v + w⟩ : GradedSection (M i) V) =
          ⟨p, ((M i).X p).res hV v + ((M i).X p).res hV w⟩ from
            Sigma.ext rfl (heq_of_eq (_root_.map_add _ v w))]
      exact (hψ.add i his W _ (hdom V y hy W hV _ (hsymb hU z hz)) p _ _).symm
  · rcases eq_or_ne i j with rfl | hij
    · obtain ⟨b, hb⟩ := hex V y hy p
      have H : ∀ t : Γ((M i).X p, V),
          ψ' V (Function.update y i ⟨p, t⟩) = b.app V le_rfl t := fun t => by
        have := hval V _ (hDomUpdate V y hy i hi ⟨p, t⟩)
        rw [Function.update_self] at this
        exact this b (hsame V y p t b hb)
      rw [H, H, b.app_smul]
    · have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hij
      have H : ∀ t, ∀ b, IsSlot V (Function.update y i ⟨p, t⟩) (y j).1 b →
          ψ' V (Function.update y i ⟨p, t⟩) = b.app V le_rfl (y j).2 := fun t b hb => by
        have := hval V _ (hDomUpdate V y hy i hi ⟨p, t⟩)
        rw [Function.update_of_ne hij.symm] at this
        exact this b hb
      obtain ⟨b, hb⟩ := hex V _ (hDomUpdate V y hy i hi ⟨p, v⟩) (y j).1
      rw [H v b hb, H (r • v) (b.smul r) fun U W hV hU z hz => ?_, LinearOn.smul_app,
        show Y.presheaf.map (homOfLE (le_refl V)).op r = r from
          ConcreteCategory.congr_hom (Y.presheaf.map_id (op V)) r]
      rw [LinearOn.smul_app, hb U W hV hU z hz, restrictTuple_update, restrictTuple_update,
        hcomm _ i hij, hcomm _ i hij,
        show GradedSection.restrict (homOfLE hV) (⟨p, r • v⟩ : GradedSection (M i) V) =
          ⟨p, Y.presheaf.map (homOfLE hV).op r • ((M i).X p).res hV v⟩ from
            Sigma.ext rfl (heq_of_eq (res_smul _ r v))]
      exact (hψ.smul i his W _ (hdom V y hy W hV _ (hsymb hU z hz)) p _ _).symm
  · have his : i ∉ s := fun h' => hi (Finset.mem_insert_of_mem h')
    have hij : i ≠ j := fun h' => hi (h' ▸ Finset.mem_insert_self j s)
    let S : Γ((K (e ⟨i, a⟩)).X m, U) → GradedSection (M i) V := fun v =>
      ⟨p, ((M i).X p).res h ((u i).app U (Function.update z a ⟨m, v⟩) p)⟩
    have hd : ∀ t, Dom V (Function.update y i (S t)) := fun t k hk => by
      rcases eq_or_ne k i with rfl | hki
      · rw [Function.update_self]
        exact ⟨U, h, _, mk_res_app h _ ((sum_update z a m _ _).trans hp)⟩
      · rw [Function.update_of_ne hki]; exact hy k hk hki
    have hyj : ∀ (W : Y.Opens) (hV : W ≤ V) (t : GradedSection (M j) W), IsSymbol e u j t →
        ∀ k ∉ s, k ≠ i → IsSymbol e u k (Function.update (restrictTuple hV y) j t k) := by
      intro W hV t ht k hk hki
      rcases eq_or_ne k j with rfl | hkj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hkj]; exact (hy k (by simp [hk, hkj]) hki).restrict hV
    have H : ∀ t, ∀ b, IsSlot V (Function.update y i (S t)) (y j).1 b →
        ψ' V (Function.update y i (S t)) = b.app V le_rfl (y j).2 := fun t b hb => by
      have := hval V _ (hd t)
      rw [Function.update_of_ne hij.symm] at this
      exact this b hb
    obtain ⟨b₁, hb₁⟩ := hex V _ (hd v) (y j).1
    obtain ⟨b₂, hb₂⟩ := hex V _ (hd w) (y j).1
    change ψ' V (Function.update y i (S (v + w))) = _ + _
    rw [H v b₁ hb₁, H w b₂ hb₂, H (v + w) (b₁ + b₂) fun U' W hV hU z' hz => ?_, LinearOn.add_app]
    rw [LinearOn.add_app, hb₁ U' W hV hU z' hz, hb₂ U' W hV hU z' hz, restrictTuple_update,
      restrictTuple_update, restrictTuple_update, hcomm _ i hij, hcomm _ i hij, hcomm _ i hij]
    have hS : ∀ t, (S t).restrict (homOfLE hV) =
        ⟨p, ((M i).X p).res (hV.trans h) ((u i).app U (Function.update z a ⟨m, t⟩) p)⟩ :=
      fun t => Sigma.ext rfl (heq_of_eq (res_res _ _ _))
    rw [hS, hS, hS]
    exact (hψ.add_symbol i his W _ (hyj W hV _ (hsymb hU z' hz)) U (hV.trans h) z a m v w p hp).symm
  · have his : i ∉ s := fun h' => hi (Finset.mem_insert_of_mem h')
    have hij : i ≠ j := fun h' => hi (h' ▸ Finset.mem_insert_self j s)
    let S : Γ((K (e ⟨i, a⟩)).X m, U) → GradedSection (M i) V := fun v =>
      ⟨p, ((M i).X p).res h ((u i).app U (Function.update z a ⟨m, v⟩) p)⟩
    have hd : ∀ t, Dom V (Function.update y i (S t)) := fun t k hk => by
      rcases eq_or_ne k i with rfl | hki
      · rw [Function.update_self]
        exact ⟨U, h, _, mk_res_app h _ ((sum_update z a m _ _).trans hp)⟩
      · rw [Function.update_of_ne hki]; exact hy k hk hki
    have hyj : ∀ (W : Y.Opens) (hV : W ≤ V) (t : GradedSection (M j) W), IsSymbol e u j t →
        ∀ k ∉ s, k ≠ i → IsSymbol e u k (Function.update (restrictTuple hV y) j t k) := by
      intro W hV t ht k hk hki
      rcases eq_or_ne k j with rfl | hkj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hkj]; exact (hy k (by simp [hk, hkj]) hki).restrict hV
    have H : ∀ t, ∀ b, IsSlot V (Function.update y i (S t)) (y j).1 b →
        ψ' V (Function.update y i (S t)) = b.app V le_rfl (y j).2 := fun t b hb => by
      have := hval V _ (hd t)
      rw [Function.update_of_ne hij.symm] at this
      exact this b hb
    obtain ⟨b, hb⟩ := hex V _ (hd v) (y j).1
    change ψ' V (Function.update y i (S (r • v))) = _ • _
    rw [H v b hb, H (r • v) (b.smul (f.appLE U V h r)) fun U' W hV hU z' hz => ?_, LinearOn.smul_app,
      show Y.presheaf.map (homOfLE (le_refl V)).op (f.appLE U V h r) = f.appLE U V h r from
        ConcreteCategory.congr_hom (Y.presheaf.map_id (op V)) _]
    rw [LinearOn.smul_app, hb U' W hV hU z' hz, restrictTuple_update, restrictTuple_update,
      hcomm _ i hij, hcomm _ i hij]
    have hS : ∀ t, (S t).restrict (homOfLE hV) =
        ⟨p, ((M i).X p).res (hV.trans h) ((u i).app U (Function.update z a ⟨m, t⟩) p)⟩ :=
      fun t => Sigma.ext rfl (heq_of_eq (res_res _ _ _))
    rw [hS, hS, hψ.smul_symbol i his W _ (hyj W hV _ (hsymb hU z' hz)) U (hV.trans h) z a m r v p hp]
    congr 1
    exact ConcreteCategory.congr_hom (f.appLE_map h (homOfLE hV).op) r

omit hu in
/-- The tuple of one variable changed, as a linear map. -/
def slotLinearOn (ψ : DegreeMultilinearMap (𝟙 Y) M G n) {V : Y.Opens}
    (y : ∀ j, GradedSection (M j) V) (j : κ) (p : ℤ) : LinearOn V ((M j).X p) G where
  app W h := AddMonoidHom.mk'
    (fun t => ψ.app W (Function.update (restrictTuple h y) j ⟨p, t⟩))
    fun t t' => ψ.map_add W _ j p t t'
  app_res {W W'} h h' t := by
    change ψ.app W' _ = G.res h' (ψ.app W _)
    refine Eq.trans (congrArg (ψ.app W') ?_) (ψ.naturality h' _).symm
    change _ = restrictTuple h' _
    rw [restrictTuple_update, restrictTuple_restrictTuple]
    rfl
  app_smul W h r t := (ψ.map_smul W _ j p r t).trans
    (congrArg (fun c : Γ(Y, (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ W) => c • ψ.app W _) (ConcreteCategory.congr_hom (Scheme.Hom.id_app W) r))

omit hu in
theorem slotLinearOn_app (ψ : DegreeMultilinearMap (𝟙 Y) M G n) {V : Y.Opens}
    (y : ∀ j, GradedSection (M j) V) (j : κ) (p : ℤ) (W : Y.Opens) (h : W ≤ V)
    (t : Γ((M j).X p, W)) :
    (slotLinearOn ψ y j p).app W h t = ψ.app W (Function.update (restrictTuple h y) j ⟨p, t⟩) :=
  rfl

/-- **Factorization through universal maps in the blocks.** -/
theorem existsUnique_factor (φ : DegreeMultilinearMap f K G n) :
    ∃! ψ : DegreeMultilinearMap (𝟙 Y) M G n,
      ∀ U x, ψ.app (f ⁻¹ᵁ U) (innerValues e u U x) = φ.app U x := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ, IsPartial e u n φ Finset.univ ψ := by
    have : ∀ s : Finset κ, ∃ ψ, IsPartial e u n φ s ψ := fun s => by
      induction s using Finset.induction with
      | empty => exact exists_isPartial_empty hu
      | insert j s hj ih => exact exists_isPartial_insert hu hj ih.choose_spec
    exact this _
  have htriv : ∀ V (y : ∀ j, GradedSection (M j) V), ∀ j ∉ (Finset.univ : Finset κ),
      IsSymbol e u j (y j) := fun V y j hj => absurd (Finset.mem_univ j) hj
  let ψ : DegreeMultilinearMap (𝟙 Y) M G n :=
    { app := fun V y => ψ₀ V y
      app_eq_zero := fun V y h => hψ₀.degree V y (htriv V y) h
      map_add := fun V y a m v w => hψ₀.add a (Finset.mem_univ a) V y (htriv V y) m v w
      map_smul := fun V y a m r v =>
        (hψ₀.smul a (Finset.mem_univ a) V y (htriv V y) m r v).trans
          (congrArg (fun c : Γ(Y, V) => c • ψ₀ V _)
            (ConcreteCategory.congr_hom (Scheme.Hom.id_app V) r).symm)
      naturality := fun h y => hψ₀.res _ y (htriv _ y) _ h }
  have hflat : ∀ (U : X.Opens) (x : ∀ i, GradedSection (K i) U),
      flatten e (fun j a => x (e ⟨j, a⟩)) = x := fun U x => funext fun i => by
    obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective i
    rw [flatten_apply]
  refine ⟨ψ, fun U x => (hψ₀.value U fun j a => x (e ⟨j, a⟩)).trans
    (congrArg (φ.app U) (hflat U x)), fun ψ₁ h₁ => ?_⟩
  have hU : ∀ (U : X.Opens) (ξ : ∀ j a, GradedSection (K (e ⟨j, a⟩)) U),
      innerValues e u U (flatten e ξ) = fun j => (u j).out U (ξ j) := fun U ξ =>
    funext fun j => congrArg ((u j).out U) (funext fun a => flatten_apply e ξ j a)
  have key : ∀ s : Finset κ, ∀ V (y : ∀ j, GradedSection (M j) V),
      (∀ j ∉ s, IsSymbol e u j (y j)) → ψ₁.app V y = ψ.app V y := fun s => by
    induction s using Finset.induction with
    | empty =>
      intro V y hy
      obtain ⟨U, h, ξ, rfl⟩ := exists_common fun j => hy j (Finset.notMem_empty j)
      refine (ψ₁.naturality h fun j => (u j).out U (ξ j)).symm.trans
        (Eq.trans ?_ (ψ.naturality h fun j => (u j).out U (ξ j)))
      refine congrArg (G.res _) ?_
      rw [← hU, h₁]
      exact ((hψ₀.value U fun j a => flatten e ξ (e ⟨j, a⟩)).trans
        (congrArg (φ.app U) (hflat U _))).symm
    | @insert j s hj ih =>
      intro V y hy
      have hself : ∀ χ : DegreeMultilinearMap (𝟙 Y) M G n,
          (slotLinearOn χ y j (y j).1).app V le_rfl (y j).2 = χ.app V y := fun χ => by
        rw [slotLinearOn_app, restrictTuple_refl, Function.update_eq_self]
      rw [← hself ψ₁, ← hself ψ]
      refine (hu j).linearOn_ext (fun U W hV hU z hz => ?_) V le_rfl _
      rw [slotLinearOn_app, slotLinearOn_app]
      refine ih W _ fun k hk => ?_
      rcases eq_or_ne k j with rfl | hkj
      · rw [Function.update_self]; exact ⟨U, hU, z, mk_res_app hU z hz⟩
      · rw [Function.update_of_ne hkj]; exact (hy k (by simp [hk, hkj])).restrict hV
  exact DegreeMultilinearMap.ext (funext fun V => funext fun y => key _ V y (htriv V y))

end ComplexMultilinearMap

end AlgebraicGeometry.Scheme
