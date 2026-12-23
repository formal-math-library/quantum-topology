import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface


open ExtendedSurface ModularFunctor.LabelSet TensorProduct

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

structure GluingPresentation (Z : LabeledExtendedSurface L) where
  surface : ExtendedSurface
  perm : Equiv.Perm surface.boundaryIndex
  equiv : Z.toExtendedSurface.carrier ≃ₜ surface.GluedSpace perm
  isGluingVia : surface.IsGluingVia perm Z.toExtendedSurface equiv

abbrev GluingPresentation.Summands {Z : LabeledExtendedSurface L} (G : GluingPresentation Z)
    (V : ModularFunctor L) : Type :=
  DirectSum (G.surface.GluingLabelings G.perm Z G.equiv) fun m => V.space ⟨G.surface, m.1⟩

def inducedIso (V : ModularFunctor L) {Z Z' : LabeledExtendedSurface L}
    (G : GluingPresentation Z) (G' : GluingPresentation Z') (f : Z.Hom Z') :
    G.Summands V ≃ₗ[ℂ] G'.Summands V :=
  (V.gluing.iso (Z := Z) G.equiv G.isGluingVia).symm ≪≫ₗ V.map f ≪≫ₗ
    V.gluing.iso (Z := Z') G'.equiv G'.isGluingVia

open scoped Classical in
def swapLabelingEquiv {Y : ExtendedSurface} {c₁ c₂ : Y.boundaryIndex} (hc : c₁ ≠ c₂)
    {Z : LabeledExtendedSurface L}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace (Equiv.swap c₁ c₂))
    (l : Y.boundaryIndex → L)
    (hl : ∀ j i, (∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap _ (Y.param i t)) →
      Z.label j = l i)
    (hZ : ∀ i, i ≠ c₁ → i ≠ c₂ →
      ∃ j, ∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap _ (Y.param i t)) :
    Y.GluingLabelings (Equiv.swap c₁ c₂) Z e ≃ L := by
  classical
  have hs : ∀ {k}, Equiv.swap c₁ c₂ k = k → k ≠ c₁ ∧ k ≠ c₂ := fun {k} hk =>
    ⟨fun h => hc.symm (by rw [h, Equiv.swap_apply_left] at hk; exact hk),
      fun h => hc (by rw [h, Equiv.swap_apply_right] at hk; exact hk)⟩
  exact
    { toFun := fun m => m.1 c₁
      invFun := fun x => ⟨fun k => if k = c₁ then x else if k = c₂ then dual x else l k,
        fun k hk => by
          dsimp only
          by_cases h₁ : k = c₁
          · rw [h₁, Equiv.swap_apply_left, if_neg hc.symm, if_pos rfl, if_pos rfl]
          · by_cases h₂ : k = c₂
            · rw [h₂, Equiv.swap_apply_right, if_pos rfl, if_neg hc.symm, if_pos rfl, dual_dual]
            · exact absurd (Equiv.swap_apply_of_ne_of_ne h₁ h₂) hk,
        fun j k hk ht => by
          dsimp only
          rw [if_neg (hs hk).1, if_neg (hs hk).2]
          exact (hl j k ht).symm⟩
      left_inv := fun m => Subtype.ext (funext fun k => by
        dsimp only
        by_cases h₁ : k = c₁
        · rw [if_pos h₁, h₁]
        · by_cases h₂ : k = c₂
          · have h := m.2.1 c₁ (by rw [Equiv.swap_apply_left]; exact hc.symm)
            rw [Equiv.swap_apply_left] at h
            rw [if_neg h₁, if_pos h₂, h₂, h]
          · obtain ⟨j, hj⟩ := hZ k h₁ h₂
            rw [if_neg h₁, if_neg h₂]
            exact (hl j k hj).symm.trans (m.2.2 j k (Equiv.swap_apply_of_ne_of_ne h₁ h₂) hj).symm)
      right_inv := fun x => if_pos rfl }

open scoped Classical in
structure PairGluing (Y₁ Y₂ : ExtendedSurface) (i₁ : Y₁.boundaryIndex) (i₂ : Y₂.boundaryIndex)
    (l : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex → L) where
  surface : ExtendedSurface
  circle : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex ≃ surface.boundaryIndex
  split : surface.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier
  split_param : ∀ i t,
    split (surface.param (circle i) t) = Sum.map (Y₁.param · t) (Y₂.param · t) i
  isDisjointUnionVia : ∀ m : surface.boundaryIndex → L,
    LabeledExtendedSurface.IsDisjointUnionVia
      ⟨Y₁, m ∘ circle ∘ Sum.inl⟩ ⟨Y₂, m ∘ circle ∘ Sum.inr⟩ ⟨surface, m⟩ split
  glued : LabeledExtendedSurface L
  equiv : glued.toExtendedSurface.carrier ≃ₜ
    surface.GluedSpace (Equiv.swap (circle (.inl i₁)) (circle (.inr i₂)))
  isGluingVia : surface.IsGluingVia _ glued.toExtendedSurface equiv
  label_eq : ∀ j i, (∀ t, equiv (glued.toExtendedSurface.param j t) =
    surface.gluingMap _ (surface.param (circle i) t)) → glued.label j = l i
  exists_param_eq : ∀ i, i ≠ .inl i₁ → i ≠ .inr i₂ → ∃ j, ∀ t,
    equiv (glued.toExtendedSurface.param j t) = surface.gluingMap _ (surface.param (circle i) t)

namespace PairGluing

variable {Y₁ Y₂ : ExtendedSurface} {i₁ : Y₁.boundaryIndex} {i₂ : Y₂.boundaryIndex}
  {l : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex → L} (V : ModularFunctor L)
  (G : PairGluing Y₁ Y₂ i₁ i₂ l)

def toGluingPresentation : GluingPresentation G.glued := ⟨G.surface, _, G.equiv, G.isGluingVia⟩

def incl (y : Y₁.carrier ⊕ Y₂.carrier) : G.glued.toExtendedSurface.carrier :=
  G.equiv.symm (G.surface.gluingMap _ (G.split.symm y))

def labelingEquiv : G.surface.GluingLabelings _ G.glued G.equiv ≃ L :=
  swapLabelingEquiv (G.circle.injective.ne Sum.inl_ne_inr) G.equiv (l ∘ G.circle.symm)
    (fun j k ht => G.label_eq j _ (by simpa only [Equiv.apply_symm_apply] using ht))
    (fun k h₁ h₂ => by
      obtain ⟨j, hj⟩ := G.exists_param_eq (G.circle.symm k)
        (fun h => h₁ (G.circle.symm_apply_eq.mp h)) (fun h => h₂ (G.circle.symm_apply_eq.mp h))
      exact ⟨j, by simpa only [Equiv.apply_symm_apply] using hj⟩)

def splitIso : G.toGluingPresentation.Summands V ≃ₗ[ℂ]
    DirectSum (G.surface.GluingLabelings _ G.glued G.equiv) fun m =>
      V.space ⟨Y₁, m.1 ∘ G.circle ∘ Sum.inl⟩ ⊗[ℂ] V.space ⟨Y₂, m.1 ∘ G.circle ∘ Sum.inr⟩ :=
  DFinsupp.mapRange.linearEquiv fun m => V.disjointUnion.iso G.split (G.isDisjointUnionVia m.1)

def diagMap (m : G.surface.GluingLabelings _ G.glued G.equiv) {l₁ : Y₁.boundaryIndex → L}
    {l₂ : Y₂.boundaryIndex → L} (h₁ : m.1 ∘ G.circle ∘ Sum.inl = l₁)
    (h₂ : m.1 ∘ G.circle ∘ Sum.inr = l₂) :
    V.space G.glued →ₗ[ℂ] V.space ⟨Y₁, l₁⟩ ⊗[ℂ] V.space ⟨Y₂, l₂⟩ := by
  subst h₁ h₂
  exact (V.disjointUnion.iso (Y₁ := ⟨Y₁, m.1 ∘ G.circle ∘ Sum.inl⟩)
      (Y₂ := ⟨Y₂, m.1 ∘ G.circle ∘ Sum.inr⟩) (Z := ⟨G.surface, m.1⟩) G.split
      (G.isDisjointUnionVia m.1)).toLinearMap ∘ₗ
    DirectSum.component ℂ (G.surface.GluingLabelings _ G.glued G.equiv)
      (fun m : G.surface.GluingLabelings _ G.glued G.equiv => V.space ⟨G.surface, m.1⟩) m ∘ₗ
      (V.gluing.iso (Z := G.glued) G.equiv G.isGluingVia).toLinearMap

def diagInclusion (m : G.surface.GluingLabelings _ G.glued G.equiv) {l₁ : Y₁.boundaryIndex → L}
    {l₂ : Y₂.boundaryIndex → L} (h₁ : m.1 ∘ G.circle ∘ Sum.inl = l₁)
    (h₂ : m.1 ∘ G.circle ∘ Sum.inr = l₂) :
    V.space ⟨Y₁, l₁⟩ ⊗[ℂ] V.space ⟨Y₂, l₂⟩ →ₗ[ℂ] V.space G.glued := by
  classical
  subst h₁ h₂
  exact (V.gluing.iso (Z := G.glued) G.equiv G.isGluingVia).symm.toLinearMap ∘ₗ
    DirectSum.lof ℂ (G.surface.GluingLabelings _ G.glued G.equiv)
      (fun m : G.surface.GluingLabelings _ G.glued G.equiv => V.space ⟨G.surface, m.1⟩) m ∘ₗ
      (V.disjointUnion.iso (Y₁ := ⟨Y₁, m.1 ∘ G.circle ∘ Sum.inl⟩)
      (Y₂ := ⟨Y₂, m.1 ∘ G.circle ∘ Sum.inr⟩) (Z := ⟨G.surface, m.1⟩) G.split
      (G.isDisjointUnionVia m.1)).symm.toLinearMap

end PairGluing

def StandardSurface.Seams.support {n : ℕ} {Q : StandardSurface n} (S : Q.Seams) :
    Set Q.carrier :=
  ⋃ j, Set.range (S.seam j)

def PairGluing.seamSet {m n : ℕ} {Q₁ : StandardSurface m} {Q₂ : StandardSurface n}
    {i₁ : Q₁.boundaryIndex} {i₂ : Q₂.boundaryIndex}
    {l : Q₁.boundaryIndex ⊕ Q₂.boundaryIndex → L}
    (G : PairGluing Q₁.toExtendedSurface Q₂.toExtendedSurface i₁ i₂ l) (S₁ : Q₁.Seams)
    (S₂ : Q₂.Seams) : Set G.glued.toExtendedSurface.carrier :=
  G.incl '' (Sum.inl '' S₁.support ∪ Sum.inr '' S₂.support)

def fMoveCircle : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 :=
  Sum.elim ![.inl 0, .inr 2, .inl 1] ![.inr 0, .inl 2, .inr 1]

structure FMove (P : StandardSurface 3) (a b c d : L) where
  source : PairGluing P.toExtendedSurface P.toExtendedSurface (P.numbering 0) (P.numbering 0)
    (Sum.elim (![one, a, b] ∘ P.numbering.symm) (![one, c, d] ∘ P.numbering.symm))
  target : PairGluing P.toExtendedSurface P.toExtendedSurface (P.numbering 0) (P.numbering 0)
    (Sum.elim (![one, b, c] ∘ P.numbering.symm) (![one, d, a] ∘ P.numbering.symm))
  move : source.glued.Hom target.glued
  framing_eq_zero : move.toExtendedMorphism.framing = 0
  map_param : ∃ h : Homeo source.glued.toExtendedSurface target.glued.toExtendedSurface,
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    ∀ k : Fin 3 ⊕ Fin 3, k ≠ .inl 0 → k ≠ .inr 0 → ∀ t,
      h.toHomeomorph (source.incl (k.map (fun j => P.param (P.numbering j) t)
        (fun j => P.param (P.numbering j) t))) =
      target.incl ((fMoveCircle k).map (fun j => P.param (P.numbering j) t)
        (fun j => P.param (P.numbering j) t))
  map_seams : ∃ (S : P.Seams)
      (h : Homeo source.glued.toExtendedSurface target.glued.toExtendedSurface),
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    (∀ k : Fin 3 ⊕ Fin 3, k ≠ .inl 0 → k ≠ .inr 0 → ∀ t,
      h.toHomeomorph (source.incl (k.map (fun j => P.param (P.numbering j) t)
        (fun j => P.param (P.numbering j) t))) =
      target.incl ((fMoveCircle k).map (fun j => P.param (P.numbering j) t)
        (fun j => P.param (P.numbering j) t))) ∧
    h.toHomeomorph '' source.seamSet S S = target.seamSet S S

def fMatrix (V : ModularFunctor L) {P : StandardSurface 3} {a b c d : L} (F : FMove P a b c d) :=
  (F.source.splitIso V).symm ≪≫ₗ
    V.inducedIso F.source.toGluingPresentation F.target.toGluingPresentation F.move ≪≫ₗ
      F.target.splitIso V

open scoped Classical in
structure SelfGluingMove {n : ℕ} (Q : StandardSurface n) (i j : Fin n) (a : L) where
  glued : LabeledExtendedSurface L
  equiv : glued.toExtendedSurface.carrier ≃ₜ
    Q.GluedSpace (Equiv.swap (Q.numbering i) (Q.numbering j))
  isGluingVia : Q.IsGluingVia _ glued.toExtendedSurface equiv
  label_eq : ∀ k, glued.label k = a
  exists_param_eq : ∀ k, k ≠ i → k ≠ j → ∃ k', ∀ t,
    equiv (glued.toExtendedSurface.param k' t) = Q.gluingMap _ (Q.param (Q.numbering k) t)
  move : glued.Hom glued
  framing_eq_zero : move.toExtendedMorphism.framing = 0
  map_param : ∃ h : Homeo glued.toExtendedSurface glued.toExtendedSurface,
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    ∀ k t, h.toHomeomorph (glued.toExtendedSurface.param k t) = glued.toExtendedSurface.param k t
  transverse : glued.toExtendedSurface.lagrangian ⊓
    glued.toExtendedSurface.lagrangian.map move.toExtendedMorphism.mappingClass.homologyMap = ⊥
  rotate_eq : finRotate n i = j
  map_seams : ∃ (S : Q.Seams) (h : Homeo glued.toExtendedSurface glued.toExtendedSurface),
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    (∀ k t, h.toHomeomorph (glued.toExtendedSurface.param k t) =
      glued.toExtendedSurface.param k t) ∧
    (∀ t, equiv (h.toHomeomorph (equiv.symm (Q.gluingMap _ (Q.param (Q.numbering i) t)))) ∈
      Q.gluingMap _ '' Set.range (S.seam i)) ∧
    (∀ u : unitInterval, equiv (h.toHomeomorph (equiv.symm (Q.gluingMap _ (S.seam i u)))) =
      Q.gluingMap _ (Q.param (Q.numbering i)
        (Q.circle.symm (Circle.exp (S.angle - 2 * Real.pi * (u : ℝ)))))) ∧
    ∀ k : Fin n, ((k ≠ i ∧ k ≠ j) ∨ (finRotate n k ≠ i ∧ finRotate n k ≠ j)) →
      ∀ u : unitInterval, u ≠ 0 → u ≠ 1 →
        equiv (h.toHomeomorph (equiv.symm (Q.gluingMap _ (S.seam k u)))) ∉
          Q.gluingMap _ '' (S.support ∪ Set.range (Q.param (Q.numbering i)))

namespace SelfGluingMove

variable {n : ℕ} {Q : StandardSurface n} {i j : Fin n} {a : L}

def toGluingPresentation (M : SelfGluingMove Q i j a) : GluingPresentation M.glued :=
  ⟨Q.toExtendedSurface, _, M.equiv, M.isGluingVia⟩

def labelingEquiv (M : SelfGluingMove Q i j a) (hij : i ≠ j) :
    Q.toExtendedSurface.GluingLabelings _ M.glued M.equiv ≃ L :=
  swapLabelingEquiv (Q.numbering.injective.ne hij) M.equiv (fun _ => a)
    (fun k _ _ => M.label_eq k)
    (fun k h₁ h₂ => by
      obtain ⟨k', hk'⟩ := M.exists_param_eq (Q.numbering.symm k)
        (fun h => h₁ (Q.numbering.symm_apply_eq.mp h))
        (fun h => h₂ (Q.numbering.symm_apply_eq.mp h))
      exact ⟨k', by simpa only [Equiv.apply_symm_apply] using hk'⟩)

end SelfGluingMove

abbrev PantsSMove (P : StandardSurface 3) (a : L) := SelfGluingMove P 1 2 a

def pantsSMatrix (V : ModularFunctor L) {P : StandardSurface 3} {a : L} (M : PantsSMove P a) :=
  V.inducedIso M.toGluingPresentation M.toGluingPresentation M.move

abbrev TorusSMove (A : StandardSurface 2) := SelfGluingMove A 0 1 (one : L)

def modularSMatrix (V : ModularFunctor L) {A : StandardSurface 2} (M : TorusSMove (L := L) A) :=
  V.inducedIso M.toGluingPresentation M.toGluingPresentation M.move

def reflectionPerm : (n : ℕ) → Equiv.Perm (Fin n)
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 1 2
  | _ => Equiv.refl _

structure StandardSurface.Reflection {n : ℕ} (Q : StandardSurface n) (S : Q.Seams)
    (σ : Equiv.Perm (Fin n)) where
  homeo : Homeo Q.toExtendedSurface Q.toExtendedSurface.reverse
  involutive : ∀ x, homeo.toHomeomorph (homeo.toHomeomorph x) = x
  map_param : ∀ j t, homeo.toHomeomorph (Q.param (Q.numbering j) t) =
    Q.param (Q.numbering (σ j)) (stdPLCircle.reflect t)
  map_seam : ∀ j, ∃ k, homeo.toHomeomorph '' Set.range (S.seam j) = Set.range (S.seam k)

namespace StandardSurface.Reflection

variable {n : ℕ} {Q : StandardSurface n} {S : Q.Seams} {σ : Equiv.Perm (Fin n)}

def hom (ψ : Q.Reflection S σ) (l l' : Fin n → L) (hl : ∀ j, l' (σ j) = dual (l j)) :
    (Q.labeled l).Hom (Q.labeled l').reverse where
  toExtendedMorphism := ⟨Quot.mk _ ψ.homeo, 0⟩
  exists_preservesLabels := ⟨ψ.homeo, rfl, fun i => by
    obtain ⟨k, rfl⟩ := Q.numbering.surjective i
    refine ⟨Q.numbering (σ k), fun t => ψ.map_param k t, ?_⟩
    show dual (l' (Q.numbering.symm (Q.numbering (σ k)))) = l (Q.numbering.symm (Q.numbering k))
    simp only [Equiv.symm_apply_apply, hl, dual_dual]⟩

def pairing (V : ModularFunctor.WithDuality L) (ψ : Q.Reflection S σ) (l l' : Fin n → L)
    (hl : ∀ j, l (σ j) = dual (l' j)) :
    (V.space (Q.labeled l)) →ₗ[ℂ] (V.space (Q.labeled l')) →ₗ[ℂ] ℂ :=
  (V.duality.pairing (Q.labeled l)).compl₂ (V.map (ψ.hom l' l hl)).toLinearMap

end StandardSurface.Reflection

structure UnorientedAction {n : ℕ} (Q : StandardSurface n) (S : Q.Seams)
    (σ : Equiv.Perm (Fin n)) (ψ : Q.Reflection S σ) where
  space : (Fin n → L) → ModuleCat.{0} ℂ
  map : ∀ {l l' : Fin n → L}, (Q.labeled l).Hom (Q.labeled l') → space l ≃ₗ[ℂ] space l'
  map_id : ∀ {l} (f : (Q.labeled l).Hom (Q.labeled l)),
    f.toExtendedMorphism = ExtendedMorphism.id _ → map f = LinearEquiv.refl ℂ _
  map_comp : ∀ {l₁ l₂ l₃ : Fin n → L} (f : (Q.labeled l₁).Hom (Q.labeled l₂))
    (g : (Q.labeled l₂).Hom (Q.labeled l₃)) (h : (Q.labeled l₁).Hom (Q.labeled l₃)),
    h.toExtendedMorphism = g.toExtendedMorphism.comp f.toExtendedMorphism →
      map h = (map f).trans (map g)
  pairing : ∀ l l' : Fin n → L, (∀ j, l (σ j) = dual (l' j)) →
    space l →ₗ[ℂ] space l' →ₗ[ℂ] ℂ
  pairing_bijective : ∀ (l l' : Fin n → L) (h : ∀ j, l (σ j) = dual (l' j)),
    Function.Bijective (pairing l l' h)
  pairing_map : ∀ {l₁ l₂ l₁' l₂' : Fin n → L} (h₁ : ∀ j, l₁ (σ j) = dual (l₁' j))
    (h₂ : ∀ j, l₂ (σ j) = dual (l₂' j)) (f : (Q.labeled l₁).Hom (Q.labeled l₂))
    (f' : (Q.labeled l₁').Hom (Q.labeled l₂')),
    (∃ g g', (Quot.mk _ g : MappingClass _ _) = f.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ g' : MappingClass _ _) = f'.toExtendedMorphism.mappingClass ∧
      ∀ x, ψ.homeo.toHomeomorph (Homeo.toHomeomorph g' x) =
        Homeo.toHomeomorph g (ψ.homeo.toHomeomorph x)) →
    f'.toExtendedMorphism.framing = -f.toExtendedMorphism.framing →
      ∀ x y, pairing l₂ l₂' h₂ (map f x) (map f' y) = pairing l₁ l₁' h₁ x y

structure CoevaluationData (A : StandardSurface 2) (a : L) where
  gluing : PairGluing A.toExtendedSurface A.toExtendedSurface (A.numbering 1) (A.numbering 0)
    (Sum.elim (![a, one] ∘ A.numbering.symm) (![one, dual a] ∘ A.numbering.symm))
  move : (A.labeled ![a, dual a]).Hom gluing.glued
  framing_eq_zero : move.toExtendedMorphism.framing = 0
  map_param : ∃ h : Homeo (A.labeled ![a, dual a]).toExtendedSurface gluing.glued.toExtendedSurface,
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    (∀ t, h.toHomeomorph (A.param (A.numbering 0) t) =
      gluing.incl (.inl (A.param (A.numbering 0) t))) ∧
    ∀ t, h.toHomeomorph (A.param (A.numbering 1) t) =
      gluing.incl (.inr (A.param (A.numbering 1) t))
  map_seams : ∃ (S : A.Seams)
      (h : Homeo (A.labeled ![a, dual a]).toExtendedSurface gluing.glued.toExtendedSurface),
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    (∀ t, h.toHomeomorph (A.param (A.numbering 0) t) =
      gluing.incl (.inl (A.param (A.numbering 0) t))) ∧
    (∀ t, h.toHomeomorph (A.param (A.numbering 1) t) =
      gluing.incl (.inr (A.param (A.numbering 1) t))) ∧
    h.toHomeomorph '' S.support = gluing.seamSet S S
  diag : gluing.surface.GluingLabelings _ gluing.glued gluing.equiv
  diag_inl : diag.1 ∘ gluing.circle ∘ Sum.inl = ![a, dual a] ∘ A.numbering.symm
  diag_inr : diag.1 ∘ gluing.circle ∘ Sum.inr = ![a, dual a] ∘ A.numbering.symm

def CoevaluationData.map (V : ModularFunctor L) {A : StandardSurface 2} {a : L}
    (C : CoevaluationData A a) : (V.space (A.labeled ![a, (dual a)])) →ₗ[ℂ]
      (V.space (A.labeled ![a, (dual a)])) ⊗[ℂ] (V.space (A.labeled ![a, (dual a)])) :=
  C.gluing.diagMap V C.diag C.diag_inl C.diag_inr ∘ₗ (V.map C.move).toLinearMap

def IsCoevaluationVector (V : ModularFunctor L) {A : StandardSurface 2} {a : L}
    (C : CoevaluationData A a) (β : (V.space (A.labeled ![a, (dual a)]))) : Prop :=
  β ≠ 0 ∧ C.map V β = β ⊗ₜ β

open scoped Classical in
structure AnnulusCollar (Y : LabeledExtendedSurface L) (i : Y.toExtendedSurface.boundaryIndex)
    (A : StandardSurface 2) (S : A.Seams) where
  gluing : PairGluing Y.toExtendedSurface A.toExtendedSurface i (A.numbering 1)
    (Sum.elim Y.label (![Y.label i, one] ∘ A.numbering.symm))
  inclusion : Y.Hom gluing.glued
  framing_eq_zero : inclusion.toExtendedMorphism.framing = 0
  isotopy : ∃ (h : Homeo Y.toExtendedSurface gluing.glued.toExtendedSurface)
      (H : C(unitInterval × Y.toExtendedSurface.carrier, gluing.glued.toExtendedSurface.carrier)),
    (Quot.mk _ h : MappingClass _ _) = inclusion.toExtendedMorphism.mappingClass ∧
    (∀ j t, gluing.equiv (h.toHomeomorph (Y.toExtendedSurface.param j t)) =
      gluing.surface.gluingMap _ (gluing.surface.param
        (gluing.circle (if j = i then .inr (A.numbering 0) else .inl j)) t)) ∧
    (∀ y, H (0, y) = gluing.incl (.inl y)) ∧ (∀ y, H (1, y) = h.toHomeomorph y) ∧
    (∀ t, Topology.IsEmbedding fun y => H (t, y)) ∧
    (∀ t j s, j ≠ i → H (t, Y.toExtendedSurface.param j s) =
      gluing.incl (.inl (Y.toExtendedSurface.param j s))) ∧
    (∀ t s, H (t, Y.toExtendedSurface.param i s) ∈ Set.range (gluing.incl ∘ Sum.inr)) ∧
    ∀ s, A.circle s = 1 → ∀ t,
      H (t, Y.toExtendedSurface.param i s) ∉ Set.range (gluing.incl ∘ Sum.inr ∘ S.seam 0)
  diag : gluing.surface.GluingLabelings _ gluing.glued gluing.equiv
  diag_inl : diag.1 ∘ gluing.circle ∘ Sum.inl = Y.label
  diag_inr : diag.1 ∘ gluing.circle ∘ Sum.inr =
    ![Y.label i, dual (Y.label i)] ∘ A.numbering.symm

def collarMap (V : ModularFunctor L) {Y : LabeledExtendedSurface L}
    {i : Y.toExtendedSurface.boundaryIndex} {A : StandardSurface 2} {S : A.Seams}
    (C : AnnulusCollar Y i A S) :
    V.space Y →ₗ[ℂ] V.space Y ⊗[ℂ] (V.space (A.labeled ![(Y.label i), (dual (Y.label i))])) :=
  C.gluing.diagMap V C.diag C.diag_inl C.diag_inr ∘ₗ (V.map C.inclusion).toLinearMap

structure CapData (P : StandardSurface 3) (D : StandardSurface 1) (A : StandardSurface 2)
    (a : L) where
  gluing : PairGluing P.toExtendedSurface D.toExtendedSurface (P.numbering 2) (D.numbering 0)
    (Sum.elim (![a, dual a, one] ∘ P.numbering.symm) ((fun _ => one) ∘ D.numbering.symm))
  move : gluing.glued.Hom (A.labeled ![a, dual a])
  framing_eq_zero : move.toExtendedMorphism.framing = 0
  map_param : ∃ h : Homeo gluing.glued.toExtendedSurface (A.labeled ![a, dual a]).toExtendedSurface,
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    ∀ (k : Fin 2) t, h.toHomeomorph (gluing.incl (.inl (P.param (P.numbering k.castSucc) t))) =
      A.param (A.numbering k) t
  map_seams : ∃ (SP : P.Seams) (SD : D.Seams) (SA : A.Seams)
      (h : Homeo gluing.glued.toExtendedSurface (A.labeled ![a, dual a]).toExtendedSurface),
    (Quot.mk _ h : MappingClass _ _) = move.toExtendedMorphism.mappingClass ∧
    (∀ (k : Fin 2) t,
      h.toHomeomorph (gluing.incl (.inl (P.param (P.numbering k.castSucc) t))) =
        A.param (A.numbering k) t) ∧
    h.toHomeomorph '' gluing.seamSet SP SD = SA.support
  diag : gluing.surface.GluingLabelings _ gluing.glued gluing.equiv
  diag_inl : diag.1 ∘ gluing.circle ∘ Sum.inl = ![a, dual a, one] ∘ P.numbering.symm
  diag_inr : diag.1 ∘ gluing.circle ∘ Sum.inr = (fun _ => one) ∘ D.numbering.symm

def CapData.map (V : ModularFunctor L) {P : StandardSurface 3} {D : StandardSurface 1}
    {A : StandardSurface 2} {a : L} (C : CapData P D A a) :
    (V.space (P.labeled ![a, (dual a), one])) ⊗[ℂ] (V.space (D.labeled (fun _ => one))) →ₗ[ℂ] (V.space (A.labeled ![a, (dual a)])) :=
  (V.map C.move).toLinearMap ∘ₗ C.gluing.diagInclusion V C.diag C.diag_inl C.diag_inr

def IsCapVector (V : ModularFunctor L) {P : StandardSurface 3} {D : StandardSurface 1}
    {A : StandardSurface 2} {a : L} (C : CapData P D A a) (βA : (V.space (A.labeled ![a, (dual a)])))
    (β₁ : (V.space (D.labeled (fun _ => one)))) (β : (V.space (P.labeled ![a, (dual a), one]))) : Prop :=
  C.map V (β ⊗ₜ β₁) = βA

def rotationMap (V : ModularFunctor L) {P : StandardSurface 3} {S : P.Seams}
    (R : StandardSurface.PantsGenerators S) {l l' : Fin 3 → L}
    (hl : ∀ j, l' (finRotate 3 j) = l j) :
    (V.space (P.labeled l)) ≃ₗ[ℂ] (V.space (P.labeled l')) :=
  V.map (P.labeledHom R.rotation.toMappingClassGroup (finRotate 3)
    (by obtain ⟨h, hh, hp, -⟩ := R.isRotation; exact ⟨h, hh, hp⟩) hl)

def rotatedCapVector (V : ModularFunctor L) {P : StandardSurface 3} {S : P.Seams}
    (R : StandardSurface.PantsGenerators S) {a : L} (β : (V.space (P.labeled ![a, (dual a), one]))) :
    (V.space (P.labeled ![one, a, (dual a)])) :=
  rotationMap V R (l := ![a, dual a, one]) (fun j => by fin_cases j <;> rfl) β

def twiceRotatedCapVector (V : ModularFunctor L) {P : StandardSurface 3} {S : P.Seams}
    (R : StandardSurface.PantsGenerators S) {a : L} (β : (V.space (P.labeled ![a, (dual a), one]))) :
    (V.space (P.labeled ![(dual a), one, a])) :=
  rotationMap V R (l := ![one, a, dual a]) (fun j => by fin_cases j <;> rfl)
    (rotatedCapVector V R β)

variable (L) in
/-- The data of a modular functor on the disk, the annulus and the pair of pants: the actions, the
twist scalars, the matrices `F` and `S` and the chosen vectors.  Of the vectors only the pairing of
`unit` with itself is fixed here; that `coev` and `cap` are non-zero coevaluation and cap vectors
(`ModularFunctor.IsCoevaluationVector`) and the equations on the matrices are not part of it. -/
structure BasicData {P : StandardSurface 3} {A : StandardSurface 2} {D : StandardSurface 1}
    {SP : P.Seams} {SA : A.Seams} {SD : D.Seams} (ψP : P.Reflection SP (reflectionPerm 3))
    (ψA : A.Reflection SA (reflectionPerm 2)) (ψD : D.Reflection SD (reflectionPerm 1)) where
  pants : UnorientedAction (L := L) P SP _ ψP
  annulus : UnorientedAction (L := L) A SA _ ψA
  disk : UnorientedAction (L := L) D SD _ ψD
  annulus_subsingleton : ∀ l : Fin 2 → L, l 0 ≠ dual (l 1) → Subsingleton (annulus.space l)
  annulus_finrank : ∀ l : Fin 2 → L, l 0 = dual (l 1) →
    Module.finrank ℂ (annulus.space l) = 1
  disk_subsingleton : ∀ l : Fin 1 → L, l 0 ≠ one → Subsingleton (disk.space l)
  disk_finrank : ∀ l : Fin 1 → L, l 0 = one → Module.finrank ℂ (disk.space l) = 1
  cap_finrank : ∀ a : L, Module.finrank ℂ (pants.space ![a, dual a, one]) = 1
  twist : L → ℂ
  twist_dual : ∀ x, twist (dual x) = twist x
  twist_one : twist one = 1
  pants_twist : ∀ (j : Fin 3) {l : Fin 3 → L} (f : (P.labeled l).Hom (P.labeled l)),
    f.toExtendedMorphism.framing = 0 → P.IsTwist j f.toExtendedMorphism.mappingClass →
      ∀ v, pants.map f v = twist (l j) • v
  annulus_twist : ∀ (j : Fin 2) {l : Fin 2 → L} (f : (A.labeled l).Hom (A.labeled l)),
    f.toExtendedMorphism.framing = 0 → A.IsTwist j f.toExtendedMorphism.mappingClass →
      ∀ v, annulus.map f v = twist (l j) • v
  disk_twist : ∀ (j : Fin 1) {l : Fin 1 → L} (f : (D.labeled l).Hom (D.labeled l)),
    f.toExtendedMorphism.framing = 0 → D.IsTwist j f.toExtendedMorphism.mappingClass →
      ∀ v, disk.map f v = twist (l j) • v
  fMatrix : ∀ a b c d : L,
    (DirectSum L fun x => pants.space ![x, a, b] ⊗[ℂ] pants.space ![dual x, c, d]) ≃ₗ[ℂ]
      DirectSum L fun y => pants.space ![y, b, c] ⊗[ℂ] pants.space ![dual y, d, a]
  pantsSMatrix : ∀ a : L, (DirectSum L fun x => pants.space ![a, x, dual x]) ≃ₗ[ℂ]
    DirectSum L fun y => pants.space ![a, y, dual y]
  sMatrix : (DirectSum L fun x => annulus.space ![x, dual x]) ≃ₗ[ℂ]
    DirectSum L fun y => annulus.space ![y, dual y]
  coev : ∀ a : L, annulus.space ![a, dual a]
  unit : disk.space fun _ => one
  cap : ∀ a : L, pants.space ![a, dual a, one]
  pairing_unit :
    disk.pairing (fun _ => one) (fun _ => one) (fun _ => dual_one.symm) unit unit = 1

open scoped Classical in
structure AnnulusDecomposition (Z : LabeledExtendedSurface L) (A : StandardSurface 2) where
  equiv : Z.toExtendedSurface.carrier ≃ₜ
    A.GluedSpace (Equiv.swap (A.numbering 0) (A.numbering 1))
  isGluingVia : A.IsGluingVia _ Z.toExtendedSurface equiv

def AnnulusDecomposition.basisVector (V : ModularFunctor L) {Z : LabeledExtendedSurface L}
    {A : StandardSurface 2} (T : AnnulusDecomposition Z A)
    (β : ∀ x : L, (V.space (A.labeled ![x, (dual x)]))) (m : A.GluingLabelings _ Z T.equiv) :
    V.space Z := by
  classical
  have h : A.labeled ![m.1 (A.numbering 0), dual (m.1 (A.numbering 0))] =
      (⟨A.toExtendedSurface, m.1⟩ : LabeledExtendedSurface L) := by
    refine congrArg (LabeledExtendedSurface.mk A.toExtendedSurface) (funext fun k => ?_)
    obtain ⟨j, rfl⟩ := A.numbering.surjective k
    have hne : A.numbering 1 ≠ A.numbering 0 := A.numbering.injective.ne (by decide)
    have hm := m.2.1 (A.numbering 0) (by rw [Equiv.swap_apply_left]; exact hne)
    rw [Equiv.swap_apply_left] at hm
    fin_cases j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.zero_eta,
        Matrix.cons_val_zero]
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.mk_one, Matrix.cons_val_one]
      exact hm.symm
  exact (V.gluing.iso (Z := Z) T.equiv T.isGluingVia).symm
    (DirectSum.of (fun m : A.GluingLabelings _ Z T.equiv => V.space ⟨A.toExtendedSurface, m.1⟩) m
      ((h ▸ LinearEquiv.refl ℂ _ : V.space (A.labeled ![m.1 (A.numbering 0),
        dual (m.1 (A.numbering 0))]) ≃ₗ[ℂ] V.space ⟨A.toExtendedSurface, m.1⟩)
          (β (m.1 (A.numbering 0)))))

def AnnulusDecomposition.preferredBasis (V : ModularFunctor L) {Z : LabeledExtendedSurface L}
    {A : StandardSurface 2} (T : AnnulusDecomposition Z A) (C : ∀ x : L, CoevaluationData A x)
    (β : ∀ x : L, {b : (V.space (A.labeled ![x, (dual x)])) // IsCoevaluationVector V (C x) b})
    (m : A.GluingLabelings _ Z T.equiv) : V.space Z :=
  T.basisVector V (fun x => (β x).1) m

end ModularFunctor
