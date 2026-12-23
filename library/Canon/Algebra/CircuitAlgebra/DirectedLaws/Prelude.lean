import Canon.Algebra.CircuitAlgebra.Directed

namespace DirectedCircuitAlgebra.WiringDiagram

/-- The inputs `κ` read as the inputs over the one input of an identity. -/
def sigmaUnitLeft (κ : Type) : κ ≃ Σ _ : Fin 1, κ where
  toFun a := ⟨0, a⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv := fun ⟨i, _⟩ => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl

/-- The inputs `ι` read as one input of an identity glued into each. -/
def sigmaUnitRight (ι : Type) : ι ≃ Σ _ : ι, Fin 1 where
  toFun i := ⟨i, 0⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv := fun ⟨_, k⟩ => by obtain rfl : k = 0 := Subsingleton.elim _ _; rfl

/-- The bijection from tails to heads made by walking through the glued points `G`, as in
`comp`. -/
noncomputable def walkEquiv {T U G : Type} [Fintype G] (F : T ⊕ G ≃ U ⊕ G) : T ≃ U where
  toFun t := ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G]
    (F (Sum.inl t))).getLeft (walk_ends F t)
  invFun u := ((Sum.elim Sum.inl fun g => F.symm (Sum.inr g))^[Fintype.card G]
    (F.symm (Sum.inl u))).getLeft (walk_ends F.symm u)
  left_inv := walk_inv F
  right_inv := walk_inv F.symm

/-- The number of closed cycles of glued points, as in `comp`. -/
noncomputable def cycleCount {T U G : Type} [Fintype G] (F : T ⊕ G ≃ U ⊕ G) : ℕ :=
  Nat.card (Quot fun a b : {g // ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G]
    (Sum.inr g)).isRight} => F (Sum.inr a.1) = Sum.inr b.1)

/-- The gluing of a composite: tails are the outer incoming points of `D` and the outgoing points
of the inputs of the `Ds j`; heads are the outer outgoing points of `D` and the incoming points of
the inputs of the `Ds j`; the glued points are the outgoing (`inl`) and incoming (`inr`) points of
the inputs of `D`. It is the gluing that `comp` walks through. -/
def glue {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    (Fin out.1 ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕
        ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1)) ≃
      (Fin out.2 ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕
        ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1)) :=
  let E : (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕ (Σ j, Fin (ins j).1) ≃
      (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕ (Σ j, Fin (ins j).2) :=
    (Equiv.sumComm _ _).trans <|
      ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).2)).trans <|
      (Equiv.sigmaSumDistrib (fun j => Fin (ins j).1) fun j => Σ k, Fin (ins' j k).2).symm.trans <|
      (Equiv.sigmaCongrRight fun j => (Ds j).arc).trans <|
      (Equiv.sigmaSumDistrib (fun j => Fin (ins j).2) fun j => Σ k, Fin (ins' j k).1).trans <|
      ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).1).symm).trans
      (Equiv.sumComm _ _)
  (Equiv.sumSumSumComm _ _ _ _).trans <| (D.arc.sumCongr E).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))

/-- The arcs of a composite are the walks through its gluing. -/
theorem comp_arc {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    (D.comp Ds).arc = walkEquiv (glue D Ds) :=
  rfl

/-- The circles of a composite are those of the outer diagram, of the inner ones, and the cycles
of its gluing. -/
theorem comp_circles {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    (D.comp Ds).circles = D.circles + ∑ j, (Ds j).circles + cycleCount (glue D Ds) :=
  rfl

/-- Gluing a diagram into the identity gives the diagram back, renumbered. -/
def IdComp : Prop :=
  ∀ {κ : Type} [Fintype κ] {ins : κ → ℕ × ℕ} {t : ℕ × ℕ} (D : WiringDiagram ins t),
    (id t).comp (fun _ : Fin 1 => D) = D.reindex (sigmaUnitLeft κ)

/-- Gluing identities into every input gives the diagram back, renumbered. -/
def CompId : Prop :=
  ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out),
    D.comp (fun j => id (ins j)) = D.reindex (sigmaUnitRight ι)

/-- Re-indexing along the identity changes nothing. -/
def ReindexRefl : Prop :=
  ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out),
    D.reindex (Equiv.refl ι) = D

/-- Re-indexing twice is re-indexing along the composite. -/
def ReindexReindex : Prop :=
  ∀ {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (e' : ι' ≃ ι'') (D : WiringDiagram ins out),
    (D.reindex e).reindex e' = D.reindex (e.trans e')

/-- Re-indexing the inner diagrams is re-indexing the composite. -/
def CompReindex : Prop :=
  ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out)
    {κ κ' : ι → Type} [∀ j, Fintype (κ j)] [∀ j, Fintype (κ' j)] {ins' : ∀ j, κ j → ℕ × ℕ}
    (e : ∀ j, κ j ≃ κ' j) (Ds : ∀ j, WiringDiagram (ins' j) (ins j)),
    D.comp (fun j => (Ds j).reindex (e j)) = (D.comp Ds).reindex (Equiv.sigmaCongrRight e)

/-- Re-indexing the outer diagram is re-indexing the composite. -/
def ReindexComp : Prop :=
  ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (e : ι ≃ ι')
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)] {ins' : ∀ j, κ j → ℕ × ℕ}
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)),
    (D.reindex e).comp (fun j' => Ds (e.symm j')) = (D.comp Ds).reindex (Equiv.sigmaCongrLeft' e)

/-- Composition is associative, up to the re-nesting of the sigma types of inputs. -/
def CompAssoc : Prop :=
  ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out)
    {κ : ι → Type} [∀ j, Fintype (κ j)] {ins' : ∀ j, κ j → ℕ × ℕ}
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) {μ : (Σ j, κ j) → Type} [∀ p, Fintype (μ p)]
    {ins'' : ∀ p, μ p → ℕ × ℕ} (Es : ∀ p, WiringDiagram (ins'' p) (ins' p.1 p.2)),
    (D.comp Ds).comp Es =
      (D.comp fun j => (Ds j).comp fun k => Es ⟨j, k⟩).reindex
        (Equiv.sigmaAssoc fun j k => μ ⟨j, k⟩).symm

/-- The target: the seven laws of composition of directed wiring diagrams. -/
structure CompositionLaws : Prop where
  /-- Gluing into the identity. -/
  id_comp : IdComp
  /-- Gluing identities. -/
  comp_id : CompId
  /-- Re-indexing along the identity. -/
  reindex_refl : ReindexRefl
  /-- Re-indexing twice. -/
  reindex_reindex : ReindexReindex
  /-- Re-indexing the inner diagrams. -/
  comp_reindex : CompReindex
  /-- Re-indexing the outer diagram. -/
  reindex_comp : ReindexComp
  /-- Associativity. -/
  comp_assoc : CompAssoc

/-- Renaming tails, heads and glued points renames the walks and keeps the cycles. -/
def WalkTransport : Prop :=
  ∀ (T U G T' U' G' : Type) [Fintype G] [Fintype G'] (F : T ⊕ G ≃ U ⊕ G) (eT : T ≃ T')
    (eU : U ≃ U') (eG : G ≃ G'),
    walkEquiv ((eT.sumCongr eG).symm.trans (F.trans (eU.sumCongr eG))) =
        eT.symm.trans ((walkEquiv F).trans eU) ∧
      cycleCount ((eT.sumCongr eG).symm.trans (F.trans (eU.sumCongr eG))) = cycleCount F

/-- The glued points `G₁ ⊕ G₂` re-sorted so that `G₂` joins the tails and heads. -/
def stageEquiv (T G₁ G₂ : Type) : (T ⊕ G₂) ⊕ G₁ ≃ T ⊕ (G₁ ⊕ G₂) :=
  (Equiv.sumAssoc T G₂ G₁).trans ((Equiv.refl T).sumCongr (Equiv.sumComm G₂ G₁))

/-- Walking through `G₁ ⊕ G₂` at once is walking through `G₁` first and then through `G₂`. -/
def StagedWalk : Prop :=
  ∀ (T U G₁ G₂ : Type) [Fintype G₁] [Fintype G₂] (F : T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂)),
    walkEquiv (walkEquiv ((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm))) =
      walkEquiv F

/-- The cycles through `G₁ ⊕ G₂` are those inside `G₁` and those of the second stage. -/
def StagedCycles : Prop :=
  ∀ (T U G₁ G₂ : Type) [Fintype G₁] [Fintype G₂] (F : T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂)),
    cycleCount F =
      cycleCount ((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)) +
        cycleCount (walkEquiv ((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)))

/-- A gluing `F` run beside a bijection `E` of passing points that touch no glued point. -/
def sumSpectator {T U G A B : Type} (F : T ⊕ G ≃ U ⊕ G) (E : A ≃ B) :
    (T ⊕ A) ⊕ G ≃ (U ⊕ B) ⊕ G :=
  ((Equiv.sumComm T A).sumCongr (Equiv.refl G)).trans <| (Equiv.sumAssoc A T G).trans <|
    ((Equiv.refl A).sumCongr F).trans <| (Equiv.sumAssoc A U G).symm.trans <|
    ((Equiv.sumComm A U).sumCongr (Equiv.refl G)).trans
      (((Equiv.refl U).sumCongr E).sumCongr (Equiv.refl G))

/-- A passing bijection beside a gluing rides along: the walks are the gluing's walks beside it,
and the cycles are the gluing's. -/
def SpectatorWalk : Prop :=
  ∀ (T U G A B : Type) [Fintype G] (F : T ⊕ G ≃ U ⊕ G) (E : A ≃ B),
    walkEquiv (sumSpectator F E) = (walkEquiv F).sumCongr E ∧
      cycleCount (sumSpectator F E) = cycleCount F

/-- A finite family of gluings run side by side, as one gluing of the sigma types. -/
def sigmaGlue {J : Type} {T U G : J → Type} (F : ∀ j, T j ⊕ G j ≃ U j ⊕ G j) :
    (Σ j, T j) ⊕ (Σ j, G j) ≃ (Σ j, U j) ⊕ (Σ j, G j) :=
  (Equiv.sigmaSumDistrib T G).symm.trans <|
    (Equiv.sigmaCongrRight F).trans (Equiv.sigmaSumDistrib U G)

/-- Gluings side by side walk side by side, and their cycles add up. -/
def SigmaFamilyWalk : Prop :=
  ∀ (J : Type) [Fintype J] (T U G : J → Type) [∀ j, Fintype (G j)]
    (F : ∀ j, T j ⊕ G j ≃ U j ⊕ G j),
    walkEquiv (sigmaGlue F) = Equiv.sigmaCongrRight (fun j => walkEquiv (F j)) ∧
      cycleCount (sigmaGlue F) = ∑ j, cycleCount (F j)

/-- The join: associativity follows from the three staged sub-lemmas and the two riding ones. -/
def CompAssocOfRoad : Prop :=
  WalkTransport → StagedWalk → StagedCycles → SpectatorWalk → SigmaFamilyWalk → CompAssoc

/-- The renumbering onto `Fin` does not depend on the chosen enumeration: two enumerations of the
inputs differ by a renumbering of `Fin`, and the two renumbered diagrams correspond along it. It is
the part of the representative lemma of the free algebra that speaks of wiring diagrams only. -/
def ReindexEnum : Prop :=
  ∀ {κ : Type} [Fintype κ] {ins : κ → ℕ × ℕ} {t : ℕ × ℕ} {m n : ℕ} (D : WiringDiagram ins t)
    (e₁ : κ ≃ Fin m) (e₂ : κ ≃ Fin n),
    ∃ ε : Fin m ≃ Fin n, ∃ h : (fun i => (ins ∘ e₁.symm) (ε.symm i)) = ins ∘ e₂.symm,
      h ▸ (D.reindex e₁).reindex ε = D.reindex e₂

end DirectedCircuitAlgebra.WiringDiagram
