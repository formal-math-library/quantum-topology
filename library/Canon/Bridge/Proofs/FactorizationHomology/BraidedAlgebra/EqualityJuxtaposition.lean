/-
Juxtaposed values given by equalities.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Juxtaposition

/-!
# Juxtaposition by equalities

Suppose the values inside a family are equal to a functor of several variables at the values inside
each disc, and renumbering the discs of either values is, as an arrow, an identity. Then the values
are juxtaposed as soon as the functor takes the morphisms of labels, the transports and the
operations inside each disc to those of the family, as arrows.

## Main results

* `HalfPlane.nonempty_juxtaposition_of_arrow_mk_eq`: the juxtaposition.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe uT uA vA u₁ v₁ uF vF

section Arrows

variable {D : Type*} [Category D]

/-- Morphisms equal as arrows commute with the equalities of their ends. -/
theorem eqToHom_square_of_arrow_mk_eq {P Q P' Q' : D} {f : P ⟶ Q} {g : P' ⟶ Q'} {a : Q ⟶ Q'}
    {b : P ⟶ P'} (h : Arrow.mk f = Arrow.mk g) (ha : ∃ e, a = eqToHom e)
    (hb : ∃ e, b = eqToHom e) : f ≫ a = b ≫ g := by
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl⟩ := hb
  simpa using Arrow.mk_injective _ _ h

/-- Morphisms that commute with equalities of their ends are equal as arrows. -/
theorem arrow_mk_eq_of_eqToHom_square {P Q P' Q' : D} {f : P ⟶ Q} {g : P' ⟶ Q'} {a : Q ⟶ Q'}
    {b : P ⟶ P'} (h : f ≫ a = b ≫ g) (ha : ∃ e, a = eqToHom e) (hb : ∃ e, b = eqToHom e) :
    Arrow.mk f = Arrow.mk g := by
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl⟩ := hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

/-- A morphism equal as an arrow to an identity is an equality. -/
theorem exists_eqToHom_of_arrow_mk_id {P Q R : D} {f : P ⟶ Q}
    (h : Arrow.mk f = Arrow.mk (𝟙 R)) : ∃ e, f = eqToHom e := by
  obtain rfl : P = R := congrArg (·.left) h
  obtain rfl : Q = P := congrArg (·.right) h
  exact ⟨rfl, Arrow.mk_injective _ _ h⟩

theorem exists_eqToHom_comp {P Q R : D} {a : P ⟶ Q} {b : Q ⟶ R} (ha : ∃ e, a = eqToHom e)
    (hb : ∃ e, b = eqToHom e) : ∃ e, a ≫ b = eqToHom e := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨p.trans q, eqToHom_trans p q⟩

/-- Equalities at either end do not change an arrow. -/
theorem arrow_mk_conj_eqToHom {P P' Q Q' : D} {a : P ⟶ P'} (g : P' ⟶ Q') {b : Q' ⟶ Q}
    (ha : ∃ e, a = eqToHom e) (hb : ∃ e, b = eqToHom e) :
    Arrow.mk (a ≫ g ≫ b) = Arrow.mk g := by
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl⟩ := hb
  simp

/-- An equality after a morphism does not change the arrow. -/
theorem arrow_mk_comp_eqToHom_right {P Q Q' : D} (g : P ⟶ Q') {b : Q' ⟶ Q}
    (hb : ∃ e, b = eqToHom e) : Arrow.mk (g ≫ b) = Arrow.mk g := by
  obtain ⟨rfl, rfl⟩ := hb
  simp

/-- An equality is an identity as an arrow. -/
theorem arrow_mk_eq_id {P Q : D} {f : P ⟶ Q} (h : ∃ e, f = eqToHom e) :
    Arrow.mk f = Arrow.mk (𝟙 Q) := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Tuples of morphisms equal as arrows are equal as arrows. -/
theorem arrow_mk_pi_ext {J : Type*} {P Q P' Q' : J → D} {f : P ⟶ Q} {g : P' ⟶ Q'}
    (h : ∀ i, Arrow.mk (f i) = Arrow.mk (g i)) : Arrow.mk f = Arrow.mk g := by
  obtain rfl : P = P' := funext fun i => congrArg (·.left) (h i)
  obtain rfl : Q = Q' := funext fun i => congrArg (·.right) (h i)
  obtain rfl : f = g := funext fun i => Arrow.mk_injective _ _ (h i)
  rfl

/-- A functor of a tuple of equalities is an equality. -/
theorem exists_eqToHom_map_pi {J : Type*} {E : J → Type*} [∀ i, Category (E i)]
    (Φ : (∀ i, E i) ⥤ D) {P Q : ∀ i, E i} (f : P ⟶ Q) (h : ∀ i, ∃ e, f i = eqToHom e) :
    ∃ e, Φ.map f = eqToHom e := by
  choose e he using h
  obtain rfl : P = Q := funext e
  obtain rfl : f = 𝟙 P := funext fun i => (he i).trans (eqToHom_refl _ _)
  exact ⟨rfl, Φ.map_id P⟩

end Arrows

variable {T : DiscSystem.{uT}} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {C : Type uF} [Category.{vF} C] {C₁ : Type u₁} [Category.{v₁} C₁]
  {w₁ : DiscSystem.Value (DiscSystem.conf 1) A C₁} {O₁ : DiscSystem.Ops w₁}

omit [MonoidalCategory A] in
/-- A change of equal families and labels is an equality. -/
theorem exists_cast_hom_eq_eqToHom {S : DiscSystem.{uT}} {E : Type*} [Category E]
    (V : DiscSystem.Value S A E) {r : ℕ} {e e' : S.Y r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : ∃ h, (V.cast he hX).hom = eqToHom h :=
  ⟨by rw [he, hX], rfl⟩

/-- If renumbering is an identity as an arrow, changing the numbering is an equality. -/
theorem exists_renumberAt_hom_eq_eqToHom (h₁ : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r))
      (c : DiscConfiguration r 1) (X : Fin r → A),
      Arrow.mk (O₁.relabelAt τ c X).hom = Arrow.mk (𝟙 (w₁.obj c X))) {m n r : ℕ}
    (d : DiscConfiguration r n) {i : Fin n} (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
    (X : Fin r → A) : ∃ e, (renumberAt O₁ d ν X).hom = eqToHom e := by
  obtain rfl : m = Nat.card (Fibre (Mor.ofConfig d).index i) :=
    Fin.equiv_iff_eq.1 ⟨ν.trans (numbering _).symm⟩
  rw [renumberAt_eq, renumberPerm, Iso.trans_hom]
  exact exists_eqToHom_comp (exists_cast_hom_eq_eqToHom _ _ _)
    (exists_eqToHom_of_arrow_mk_id (h₁ _ _ _))

omit [Category.{vA} A] [MonoidalCategory A] in
/-- Numberings of the discs inside a disc whose discs are each met by one smaller disc. -/
theorem exists_numbering_compConfig {s r n : ℕ} (c : DiscConfiguration s r)
    (d : DiscConfiguration r n) (i : Fin n)
    (h : ∀ a, d.target a = i → ∃! b, c.target b = a) :
    ∃ (μ : Fin (Nat.card (Fibre (Mor.ofConfig d).index i)) ≃
        Fibre (Mor.ofConfig (compConfig c d)).index i)
      (ν : Fin (Nat.card (Fibre (Mor.ofConfig d).index i)) ≃ Fibre (Mor.ofConfig d).index i),
      ∀ a, c.target (μ a).1 = (ν a).1 := by
  let f : Fibre (Mor.ofConfig (compConfig c d)).index i → Fibre (Mor.ofConfig d).index i :=
    fun b => ⟨c.target b.1, b.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b b' e => Subtype.ext ?_, fun a => ?_⟩
    · exact (h _ (Option.some_injective _ b.2)).unique rfl (congrArg Subtype.val e).symm
    · obtain ⟨b, hb, -⟩ := h a.1 (Option.some_injective _ a.2)
      exact ⟨⟨b, (congrArg (fun j => some (d.target j)) hb).trans a.2⟩, Subtype.ext hb⟩
  refine ⟨(numbering _).trans (Equiv.ofBijective f hf).symm, numbering _, fun a => ?_⟩
  exact congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply f hf (numbering _ a))

/-- **Values equal to juxtaposed ones, compatibly with the operations, are juxtaposed.** -/
theorem nonempty_juxtaposition_of_arrow_mk_eq {v : DiscSystem.Value T A C} {O : DiscSystem.Ops v}
    {n : ℕ} {y : T.Y n} {J : (Fin n → C₁) ⥤ C}
    (hobj : ∀ {r : ℕ} (d : DiscConfiguration r n) (X : Fin r → A),
      J.obj (fun i => w₁.obj (subConfig d (numbering _))
        fun a => X (numbering (Fibre (Mor.ofConfig d).index i) a).1) = v.obj (T.pre d y) X)
    (hmap : ∀ {r : ℕ} (d : DiscConfiguration r n) {X Y : Fin r → A} (φ : X ⟶ Y),
      Arrow.mk (J.map fun i => ((w₁ _).obj ⟨subConfig d (numbering _)⟩).map
        fun a => φ (numbering (Fibre (Mor.ofConfig d).index i) a).1) =
          Arrow.mk (((v r).obj ⟨T.pre d y⟩).map φ))
    (htransport : ∀ {r : ℕ} {m : Fin n → ℕ} {d d' : DiscConfiguration r n} (P : Path d d')
      (μ : ∀ i, Fin (m i) ≃ Fibre (Mor.ofConfig d).index i)
      (μ' : ∀ i, Fin (m i) ≃ Fibre (Mor.ofConfig d').index i)
      (hμ : ∀ i a, (μ i a).1 = (μ' i a).1) (X : Fin r → A),
      Arrow.mk (J.map fun i =>
        (w₁.transport (subPath P (μ i) (μ' i) (hμ i)) fun a => X (μ i a).1).hom) =
        Arrow.mk (v.transport (P.map ((T.orbitMap y).toMap r).continuous) X).hom)
    (h₁ : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (c : DiscConfiguration r 1) (X : Fin r → A),
      Arrow.mk (O₁.relabelAt τ c X).hom = Arrow.mk (𝟙 (w₁.obj c X)))
    (h : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : T.Y r) (X : Fin r → A),
      Arrow.mk (O.relabelAt τ e X).hom = Arrow.mk (𝟙 (v.obj e X)))
    (hfuse : ∀ {r : ℕ} (d : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A) {P Q : Fin n → C₁}
      (t : P ⟶ Q),
      (∀ i (hx : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
        (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}),
        Arrow.mk (t i) =
          Arrow.mk (O₁.fuseAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i hx ν))
            fun a => X (pairNumbering r (Mor.ofConfig d).index i hx ν a).1).hom) →
      (∀ i (_ : ¬(Mor.ofConfig d).index 0 = some i),
        ∃ (m : ℕ) (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i),
        Arrow.mk (t i) =
          Arrow.mk (𝟙 (w₁.obj (subConfig d ν) fun a => (DiscTuple.merge A r).obj X (ν a).1))) →
      Arrow.mk (J.map t) = Arrow.mk (O.fuseAt (T.pre d y) X).hom)
    (hunit : ∀ {r : ℕ} (d : DiscConfiguration (r + 1) n) (X : Fin r → A) {P Q : Fin n → C₁}
      (t : P ⟶ Q),
      (∀ i (hx : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
        (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}),
        Arrow.mk (t i) =
          Arrow.mk (O₁.unitAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i hx ν))
            fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom) →
      (∀ i (_ : ¬(Mor.ofConfig d).index 0 = some i),
        ∃ (m : ℕ) (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i),
        Arrow.mk (t i) =
          Arrow.mk (𝟙 (w₁.obj (subConfig d ν) fun a => (DiscTuple.addUnit A r).obj X (ν a).1))) →
      Arrow.mk (J.map t) = Arrow.mk (O.unitAt (T.pre d y) X).hom) :
    Nonempty (Juxtaposition O O₁ y J) := by
  have hr : ∀ {m r : ℕ} (d : DiscConfiguration r n) {i : Fin n}
      (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A),
      ∃ e, (renumberAt O₁ d ν X).hom = eqToHom e := fun d _ ν X =>
    exists_renumberAt_hom_eq_eqToHom h₁ d ν X
  refine ⟨{ iso := fun d X => eqToIso (hobj d X)
            natural := fun d _ _ φ =>
              eqToHom_square_of_arrow_mk_eq (hmap d φ) ⟨hobj d _, rfl⟩ ⟨hobj d _, rfl⟩
            transport := ?_, relabel := ?_, fuse := ?_, unit := ?_ }⟩
  · intro r d d' P X t ht
    have hidx : (Mor.ofConfig d).index = (Mor.ofConfig d').index :=
      Mor.index_eq_of_joined ⟨P.map ofConfigMap.continuous⟩
    let μ' := fun i => (numbering (Fibre (Mor.ofConfig d).index i)).trans
      (Equiv.subtypeEquivRight fun j => by rw [hidx])
    refine eqToHom_square_of_arrow_mk_eq (Eq.trans ?_
      (htransport P (fun i => numbering (Fibre (Mor.ofConfig d).index i)) μ' (fun _ _ => rfl) X))
      ⟨hobj _ _, rfl⟩ ⟨hobj _ _, rfl⟩
    refine congrArg J.mapArrow.obj (arrow_mk_pi_ext fun i => ?_)
    exact (arrow_mk_eq_of_eqToHom_square (ht i (numbering _) (μ' i) fun _ => rfl) (hr _ _ _)
      (hr _ _ _)).trans (arrow_mk_comp_eqToHom_right _ (exists_cast_hom_eq_eqToHom _ _ _))
  · intro r τ d X t ht
    have ht' : ∀ i, ∃ e, t i = eqToHom e := fun i => by
      obtain ⟨μ, ν, hμ⟩ := exists_numbering_compConfig (DiscConfiguration.relabel τ) d i
        fun a _ => τ.bijective.existsUnique a
      have e := arrow_mk_eq_of_eqToHom_square (ht i μ ν hμ) (hr _ _ _) (hr _ _ _)
      obtain ⟨q, hq⟩ := exists_cast_hom_eq_eqToHom w₁ (subConfig_relabel τ d μ ν hμ)
        (show (fun a => (X ∘ τ) (μ a).1) = fun a => X (ν a).1 from
          funext fun a => congrArg X (hμ a))
      exact exists_eqToHom_of_arrow_mk_id (e.trans (arrow_mk_eq_id ⟨q, hq⟩))
    obtain ⟨p, hp⟩ := exists_eqToHom_comp (exists_eqToHom_map_pi J t ht')
      (b := (eqToIso (hobj d X)).hom) ⟨hobj d X, rfl⟩
    obtain ⟨q, hq⟩ := exists_eqToHom_comp (a := (eqToIso (hobj _ (X ∘ τ))).hom) ⟨hobj _ _, rfl⟩
      (exists_eqToHom_comp
        (exists_cast_hom_eq_eqToHom v (T.pre_pre (DiscConfiguration.relabel τ) d y).symm rfl)
        (exists_eqToHom_of_arrow_mk_id (h τ (T.pre d y) X)))
    exact hp.trans hq.symm
  · intro r d X t ht hne
    refine (eqToHom_square_of_arrow_mk_eq (hfuse d X t (fun i hx s ν => ?_) fun i hx => ?_)
      ⟨hobj _ _, rfl⟩
      (exists_eqToHom_comp ⟨hobj _ _, rfl⟩ (exists_cast_hom_eq_eqToHom _ _ _))).trans
        (Category.assoc _ _ _)
    · refine (arrow_mk_eq_of_eqToHom_square (ht i hx ν ?_) (hr _ _ _) (hr _ _ _)).trans
        (arrow_mk_conj_eqToHom _ (exists_cast_hom_eq_eqToHom _ _ _)
          (exists_cast_hom_eq_eqToHom _ _ _))
      exact funext (Fin.cases rfl fun _ => rfl)
    · obtain ⟨μ, ν, hμ⟩ := exists_numbering_compConfig (DiscConfiguration.pair r) d i fun a ha => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e : a = 0 => hx (e ▸ congrArg some ha)
        refine ⟨j.succ.succ, rfl, fun b hb => ?_⟩
        induction b using Fin.cases with
        | zero => exact absurd hb.symm (Fin.succ_ne_zero j)
        | succ b => exact congrArg Fin.succ hb
      have hμ' : ∀ a, (μ a).1 = (ν a).1.succ := fun a => by
        obtain ⟨b, hb⟩ : ∃ b, (μ a).1 = Fin.succ b := by
          refine (Fin.exists_succ_eq.2 fun e => hx ?_).imp fun _ => Eq.symm
          exact (congrArg (fun b => some (d.target ((DiscConfiguration.pair r).target b)))
            e).symm.trans (μ a).2
        rw [hb, ← hμ a, hb]
        rfl
      have hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1 :=
        funext fun a => by
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun e : (ν a).1 = 0 => hx (e ▸ (ν a).2)
          rw [hμ' a, ← hj]
          rfl
      exact ⟨_, ν, (arrow_mk_eq_of_eqToHom_square (hne i hx μ ν hμ' hX) (hr _ _ _)
        (hr _ _ _)).trans (arrow_mk_eq_id (exists_cast_hom_eq_eqToHom _ _ _))⟩
  · intro r d X t ht hne
    refine (eqToHom_square_of_arrow_mk_eq (hunit d X t (fun i hx s ν => ?_) fun i hx => ?_)
      ⟨hobj _ _, rfl⟩
      (exists_eqToHom_comp ⟨hobj _ _, rfl⟩ (exists_cast_hom_eq_eqToHom _ _ _))).trans
        (Category.assoc _ _ _)
    · refine (arrow_mk_eq_of_eqToHom_square (ht i hx ν ?_) (hr _ _ _) (hr _ _ _)).trans
        (arrow_mk_conj_eqToHom _ (exists_cast_hom_eq_eqToHom _ _ _)
          (exists_cast_hom_eq_eqToHom _ _ _))
      exact funext (Fin.cases rfl fun _ => rfl)
    · obtain ⟨μ, ν, hμ⟩ := exists_numbering_compConfig (DiscConfiguration.drop r) d i fun a ha => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e : a = 0 => hx (e ▸ congrArg some ha)
        exact ⟨j, rfl, fun b hb => Fin.succ_injective _ hb⟩
      have hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1 :=
        funext fun a => by
          rw [← hμ a]
          rfl
      exact ⟨_, ν, (arrow_mk_eq_of_eqToHom_square (hne i hx μ ν hμ hX) (hr _ _ _)
        (hr _ _ _)).trans (arrow_mk_eq_id (exists_cast_hom_eq_eqToHom _ _ _))⟩

end FactorizationHomology.Bridge.HalfPlane

end
