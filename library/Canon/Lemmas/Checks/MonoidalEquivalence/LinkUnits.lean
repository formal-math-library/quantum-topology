/-
Links of corepresentations: associators, units and existence.
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.Links

/-!
# Structure isomorphisms and existence of links

## Main results

* `Checks.MonoidalEquivalence.Link.Rel.associator`,
  `Checks.MonoidalEquivalence.Link.Rel.leftUnitor`,
  `Checks.MonoidalEquivalence.Link.Rel.rightUnitor`: the structure isomorphisms are related.
* `Checks.MonoidalEquivalence.exists_link`, `Checks.MonoidalEquivalence.exists_link_left`: every
  corepresentation is linked with one of the other quantum group, in both directions.
-/

open CategoryTheory MonoidalCategory UnitaryCorep CompactMatrixQuantumGroup

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w} {X : I → UnitaryCorep G} {Y : J → UnitaryCorep H} {ε : I} {ε' : J}

/-- Frames of three joined words do not depend on the bracketing. -/
theorem frame_assoc {U V W : UnitaryCorep G} {u v w : FreeSemigroup I} (s : word X u ⟶ U)
    (t : word X v ⟶ V) (r : word X w ⟶ W) {c : word X (u * v * w) ⟶ word X (u * (v * w))}
    (hc : IsCastHom c) :
    ((join X (u * v) w).inv ≫ (((join X u v).inv ≫ (s ⊗ₘ t)) ⊗ₘ r)) ≫ (α_ U V W).hom =
      c ≫ (join X u (v * w)).inv ≫ (s ⊗ₘ ((join X v w).inv ≫ (t ⊗ₘ r))) := by
  have h : (join X (u * v) w).inv ≫ ((join X u v).inv ▷ word X w) ≫ (α_ _ _ _).hom =
      c ≫ (join X u (v * w)).inv ≫ (word X u ◁ (join X v w).inv) :=
    IsCastHom.unique
      ((isCastHom_inv (isCastHom_join _ _)).comp
        ((isCastHom_whiskerRight _ (isCastHom_inv (isCastHom_join _ _))).comp
          (isCastHom_associator _ _ _)))
      (hc.comp ((isCastHom_inv (isCastHom_join _ _)).comp
        (isCastHom_whiskerLeft _ (isCastHom_inv (isCastHom_join _ _)))))
  have e₁ : ((join X u v).inv ≫ (s ⊗ₘ t)) ⊗ₘ r =
      ((join X u v).inv ▷ word X w) ≫ ((s ⊗ₘ t) ⊗ₘ r) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e₂ : s ⊗ₘ ((join X v w).inv ≫ (t ⊗ₘ r)) =
      (word X u ◁ (join X v w).inv) ≫ (s ⊗ₘ (t ⊗ₘ r)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [e₁, e₂, Category.assoc, Category.assoc, associator_naturality]
  simpa only [Category.assoc] using congrArg (· ≫ (s ⊗ₘ (t ⊗ₘ r))) h

/-- The trivial word in front of a frame is removed by an identification. -/
theorem frame_leftUnitor {V : UnitaryCorep G} {u w : FreeSemigroup I} {e : word X u ⟶ 𝟙_ _}
    (he : IsCastHom e) (s : word X w ⟶ V) {c : word X (u * w) ⟶ word X w} (hc : IsCastHom c) :
    ((join X u w).inv ≫ (e ⊗ₘ s)) ≫ (λ_ V).hom = c ≫ s := by
  have h : (join X u w).inv ≫ (e ▷ word X w) ≫ (λ_ _).hom = c :=
    IsCastHom.unique ((isCastHom_inv (isCastHom_join _ _)).comp
      ((isCastHom_whiskerRight _ he).comp (isCastHom_leftUnitor _))) hc
  rw [← h, tensorHom_def]
  simp only [Category.assoc, leftUnitor_naturality]

/-- The trivial word behind a frame is removed by an identification. -/
theorem frame_rightUnitor {V : UnitaryCorep G} {u w : FreeSemigroup I} {e : word X u ⟶ 𝟙_ _}
    (he : IsCastHom e) (s : word X w ⟶ V) {c : word X (w * u) ⟶ word X w} (hc : IsCastHom c) :
    ((join X w u).inv ≫ (s ⊗ₘ e)) ≫ (ρ_ V).hom = c ≫ s := by
  have h : (join X w u).inv ≫ (word X w ◁ e) ≫ (ρ_ _).hom = c :=
    IsCastHom.unique ((isCastHom_inv (isCastHom_join _ _)).comp
      ((isCastHom_whiskerLeft _ he).comp (isCastHom_rightUnitor _))) hc
  rw [← h, tensorHom_def']
  simp only [Category.assoc, rightUnitor_naturality]

namespace Link

variable {φ : IntertwinerEquiv X Y ε ε'} {U V W : UnitaryCorep G} {U' V' W' : UnitaryCorep H}

/-- The associators are related. -/
theorem Rel.associator (P : Link φ U U') (Q : Link φ V V') (R : Link φ W W') :
    ((P.tensor Q).tensor R).Rel (P.tensor (Q.tensor R)) (α_ U V W).hom (α_ U' V' W').hom := by
  refine .of_index (fun a => (a.1.1, (a.1.2, a.2))) fun a => ?_
  have e : P.wd a.1.1 * Q.wd a.1.2 * R.wd a.2 = P.wd a.1.1 * (Q.wd a.1.2 * R.wd a.2) :=
    mul_assoc _ _ _
  have hc := isCastHom_eqToHom (congrArg (word X) e)
  exact ⟨_, frame_assoc _ _ _ hc, frame_assoc _ _ _ (φ.isCastHom_map e hc)⟩

/-- The identification of the word of the trivial class with the trivial corepresentation. -/
def unitHom (hε : X ε = 𝟙_ (UnitaryCorep G)) : word X (.of ε) ⟶ 𝟙_ (UnitaryCorep G) :=
  eqToHom hε

/-- It is an identification. -/
theorem isCastHom_unitHom (hε : X ε = 𝟙_ (UnitaryCorep G)) : IsCastHom (unitHom hε) :=
  isCastHom_eqToHom hε

/-- The trivial corepresentations are linked. -/
def unit (φ : IntertwinerEquiv X Y ε ε') (hε : X ε = 𝟙_ (UnitaryCorep G))
    (hε' : Y ε' = 𝟙_ (UnitaryCorep H)) :
    Link φ (𝟙_ (UnitaryCorep G)) (𝟙_ (UnitaryCorep H)) where
  index := Unit
  wd _ := .of ε
  left _ := unitHom hε
  right _ := unitHom (X := fun x => Y (φ.toEquiv x)) ((congrArg Y φ.map_unit).trans hε')
  sum_left := (Fintype.sum_unique (ι := Unit) _).trans
    (isCastHom_comp_dagger (isCastHom_unitHom hε)).2
  sum_right := (Fintype.sum_unique (ι := Unit) _).trans
    (isCastHom_comp_dagger (isCastHom_unitHom _)).2
  pair _ _ := by
    rw [(isCastHom_comp_dagger (isCastHom_unitHom _)).1,
      (isCastHom_comp_dagger (isCastHom_unitHom _)).1]
    exact φ.map_one ε

variable {hε : X ε = 𝟙_ (UnitaryCorep G)} {hε' : Y ε' = 𝟙_ (UnitaryCorep H)}

/-- The left unitors are related. -/
theorem Rel.leftUnitor (P : Link φ V V') :
    ((unit φ hε hε').tensor P).Rel P (λ_ V).hom (λ_ V').hom := by
  refine .of_index (fun a => a.2) fun a => ?_
  obtain ⟨c, h₁, h₂⟩ := φ.exists_isCastHom_map_left hε (P.wd a.2)
  exact ⟨c, frame_leftUnitor (isCastHom_unitHom hε) _ h₁,
    frame_leftUnitor (isCastHom_unitHom (X := fun x => Y (φ.toEquiv x))
      ((congrArg Y φ.map_unit).trans hε')) _ h₂⟩

/-- The right unitors are related. -/
theorem Rel.rightUnitor (P : Link φ V V') :
    (P.tensor (unit φ hε hε')).Rel P (ρ_ V).hom (ρ_ V').hom := by
  refine .of_index (fun a => a.1) fun a => ?_
  obtain ⟨c, h₁, h₂⟩ := φ.exists_isCastHom_map_right hε (P.wd a.1)
  exact ⟨c, frame_rightUnitor (isCastHom_unitHom hε) _ h₁,
    frame_rightUnitor (isCastHom_unitHom (X := fun x => Y (φ.toEquiv x))
      ((congrArg Y φ.map_unit).trans hε')) _ h₂⟩

end Link

variable (φ : IntertwinerEquiv X Y ε ε')

/-- Orthogonal sums of corresponding representatives are linked. -/
def linkOfSums {k : ℕ} (x : Fin k → I) {V : UnitaryCorep G} {V' : UnitaryCorep H}
    (S : ∀ a, X (x a) ⟶ V) (S' : ∀ a, Y (φ.toEquiv (x a)) ⟶ V')
    (h₁ : ∀ a, S a ≫ TensorCat.DaggerCategory.dagger (S a) = 𝟙 _)
    (h₀ : ∀ a b, a ≠ b → S a ≫ TensorCat.DaggerCategory.dagger (S b) = 0)
    (hs : ∑ a, TensorCat.DaggerCategory.dagger (S a) ≫ S a = 𝟙 V)
    (h₁' : ∀ a, S' a ≫ TensorCat.DaggerCategory.dagger (S' a) = 𝟙 _)
    (h₀' : ∀ a b, a ≠ b → S' a ≫ TensorCat.DaggerCategory.dagger (S' b) = 0)
    (hs' : ∑ a, TensorCat.DaggerCategory.dagger (S' a) ≫ S' a = 𝟙 V') : Link φ V V' where
  index := Fin k
  wd a := .of (x a)
  left := S
  right := S'
  sum_left := hs
  sum_right := hs'
  pair a b := by
    by_cases hab : a = b
    · subst hab
      exact (congrArg (φ.map _ _) (h₁ a)).trans ((φ.map_one _).trans (h₁' a).symm)
    · exact (congrArg (φ.map _ _) (h₀ a b hab)).trans ((map_zero _).trans (h₀' a b hab).symm)

/-- Every corepresentation of `G` is linked with one of `H`. -/
theorem exists_link (hX : IsRepresentatives X ε) (V : UnitaryCorep G) :
    ∃ V', Nonempty (Link φ V V') := by
  obtain ⟨k, x, S, h₁, h₀, hs⟩ := hX.exists_decomposition V
  obtain ⟨S', h₁', h₀', hs'⟩ := exists_inclusions fun a => Y (φ.toEquiv (x a))
  exact ⟨_, ⟨linkOfSums φ x S S' h₁ h₀ hs h₁' h₀' hs'⟩⟩

/-- Every corepresentation of `H` is linked with one of `G`. -/
theorem exists_link_left (hY : IsRepresentatives Y ε') (V' : UnitaryCorep H) :
    ∃ V, Nonempty (Link φ V V') := by
  obtain ⟨k, y, S', h₁', h₀', hs'⟩ := hY.exists_decomposition V'
  obtain ⟨x, rfl⟩ : ∃ x : Fin k → I, (fun a => φ.toEquiv (x a)) = y :=
    ⟨fun a => φ.toEquiv.symm (y a), funext fun a => φ.toEquiv.apply_symm_apply _⟩
  obtain ⟨S, h₁, h₀, hs⟩ := exists_inclusions fun a => X (x a)
  exact ⟨_, ⟨linkOfSums φ x S S' h₁ h₀ hs h₁' h₀' hs'⟩⟩

end Checks.MonoidalEquivalence
