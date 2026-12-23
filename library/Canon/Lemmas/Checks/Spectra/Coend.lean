import Canon.CobordismProgram.DeloopingSpectrum

/-!
# The spectrum of a Γ-space by words

A Γ-space `A` extends to pointed simplicial sets `K`: a simplex of `A(K)` is a class of words
`[x₁, …, xₘ; a]`, simplices `xᵢ` of `K` with a simplex `a` of `A⟨m⟩`, where a pointed map may be
moved from the simplex to the letters.  When `A⟨0⟩` is a point, the levels of the spectrum of `A`
are these extensions at the simplicial spheres, and the structure maps are the assembly maps, which
smash every letter of a word with the simplex of the circle.

## Main results

* `Checks.Spectra.levelValue_bijective`: the levels are the classes of words in the spheres.
* `Checks.Spectra.map_levelValue`: the simplicial operators act on the letters and on the simplex.
* `Checks.Spectra.σ_levelValue`: the structure map smashes every letter.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram

namespace Checks.Spectra

variable (A : SegalGamma ⥤ SSet.{0}) {S T : SegalGamma} {n : ℕ} {k l : SimplexCategoryᵒᵖ}

/-- The letters from a finite pointed set: its elements, the base point among them. -/
abbrev Letter (S : SegalGamma) : Type :=
  Fin ((show ℕ from S) + 1)

/-- The pointed map out of `⟨m⟩` with given values at the points other than the base point. -/
def tupleMap {m : ℕ} (x : Fin m → Letter S) : @Quiver.Hom SegalGamma _ m S :=
  InducedCategory.homMk { toFun := (Fin.cons 0 x : Fin (m + 1) → Letter S), map_point := rfl }

/-- Two pointed maps out of `⟨m⟩` agree when they agree off the base point. -/
theorem eq_tupleMap {m : ℕ} (f : @Quiver.Hom SegalGamma _ m S) (x : Fin m → Letter S)
    (h : ∀ i : Fin m, f.hom.toFun i.succ = x i) : f = tupleMap x :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i =>
    Fin.cases f.hom.map_point (fun i => h i) i))

variable (S k) in
/-- The words in a finite pointed set, with a simplex of `A⟨m⟩` for a word of length `m`. -/
abbrev Word : Type :=
  Σ m : ℕ, (Fin m → Letter S) × (A.obj m).obj k

/-- The relation of the coend: `(x₁, …, xₙ; α a)` and `(x_{α 1}, …, x_{α m}; a)` are identified
for every pointed map `α`, the letter `x₀` being the base point. -/
def WordRel (p q : Word A S k) : Prop :=
  ∃ α : @Quiver.Hom SegalGamma _ q.1 p.1, p.2.2 = (A.map α).app k q.2.2 ∧
    ∀ i : Fin q.1, q.2.1 i = (Fin.cons 0 p.2.1 : Fin (p.1 + 1) → Letter S) (α.hom.toFun i.succ)

/-- The value of a word: the image of its simplex under the pointed map with the given letters. -/
def wordValue : Quot (WordRel A (S := S) (k := k)) → (A.obj S).obj k :=
  Quot.lift (fun p => (A.map (tupleMap p.2.1)).app k p.2.2) (by
    rintro p q ⟨α, h, hx⟩
    have : tupleMap q.2.1 = α ≫ tupleMap p.2.1 :=
      (eq_tupleMap _ _ fun i => (hx i).symm).symm
    rw [this, h, A.map_comp]
    rfl)

/-- Every simplex of `A⟨N⟩` is the value of a word, unique up to the relation. -/
theorem wordValue_bijective : Function.Bijective (wordValue A (S := S) (k := k)) := by
  have key (w : Quot (WordRel A (S := S) (k := k))) :
      w = Quot.mk _ ⟨(show ℕ from S), Fin.succ, wordValue A w⟩ := by
    obtain ⟨p⟩ := w
    exact (Quot.sound ⟨tupleMap p.2.1, rfl, fun i =>
      (Fin.cases (motive := fun j => (Fin.cons 0 Fin.succ : Letter S → Letter S) j = j)
        rfl (fun _ => rfl) (p.2.1 i)).symm⟩).symm
  refine ⟨fun v w h => by rw [key v, key w, h], fun a =>
    ⟨Quot.mk _ ⟨(show ℕ from S), Fin.succ, a⟩, ?_⟩⟩
  change (A.map (tupleMap Fin.succ)).app k a = a
  rw [← eq_tupleMap (𝟙 S) Fin.succ fun _ => rfl, A.map_id]
  rfl

/-- A word in the sphere `S^n` gives a simplex of the `n`-th level of the spectrum. -/
def levelValue (w : Quot (WordRel A (S := (sphereIndex n).obj k) (k := k))) :
    ((deloopingSpectrumSSet A).X n).obj k :=
  Quot.mk _ (some (wordValue A w))

/-- When `A⟨0⟩` is a point, the `n`-th level of the spectrum is the set of words in `S^n` with a
simplex of `A`, up to the relation of the coend. -/
theorem levelValue_bijective (h : Unique ((A.obj (0 : ℕ)).obj k)) :
    Function.Bijective (levelValue A : _ → ((deloopingSpectrumSSet A).X n).obj k) := by
  refine Function.Bijective.comp (g := fun a => (Quot.mk (CollapseRel A _) (some a) :
    ((deloopingSpectrumSSet A).X n).obj k)) ⟨fun a b hab => ?_, ?_⟩ (wordValue_bijective A)
  · refine congrArg (Quot.lift (fun a : Option _ =>
      a.elim ((A.map (fromZero ((sphereIndex n).obj k))).app k h.default) id) ?_) hab
    rintro _ _ ⟨rfl, x, rfl⟩
    exact congrArg ((A.map (fromZero _)).app k) (h.uniq x)
  · rintro ⟨_ | a⟩
    · exact ⟨(A.map (fromZero _)).app k h.default, Quot.sound ⟨rfl, h.default, rfl⟩⟩
    · exact ⟨a, rfl⟩

/-- The map out of `⟨m⟩` given by letters, followed by a pointed map, is given by their images. -/
theorem map_tupleMap (f : S ⟶ T) {m : ℕ} (x : Fin m → Letter S) :
    tupleMap x ≫ f = tupleMap fun i => f.hom.toFun (x i) :=
  eq_tupleMap _ _ fun _ => rfl

/-- The simplicial operators act on the letters of a word and on its simplex. -/
theorem map_levelValue (θ : k ⟶ l) {m : ℕ} (x : Fin m → Letter ((sphereIndex n).obj k))
    (a : (A.obj m).obj k) :
    ((deloopingSpectrumSSet A).X n).map θ (levelValue A (Quot.mk _ ⟨m, x, a⟩)) =
      levelValue A (Quot.mk _ ⟨m, fun i => ((sphereIndex n).map θ).hom.toFun (x i),
        (A.obj m).map θ a⟩) := by
  refine congrArg (fun b => Quot.mk _ (some b)) ?_
  change (A.obj _).map θ ((A.map ((sphereIndex n).map θ)).app k ((A.map (tupleMap x)).app k a)) =
    (A.map (tupleMap _)).app l ((A.obj m).map θ a)
  rw [← map_tupleMap, A.map_comp]
  exact (NatTrans.naturality_apply (A.map (tupleMap x) ≫ A.map ((sphereIndex n).map θ)) θ a).symm

/-- The structure map sends `[x₁, …, xₘ; a]` and a simplex `e` of the interval to
`[x₁ ∧ e, …, xₘ ∧ e; a]`. -/
theorem σ_levelValue {m : ℕ} (x : Fin m → Letter ((sphereIndex n).obj k)) (a : (A.obj m).obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    ((deloopingSpectrumSSet A).σ n).app k (levelValue A (Quot.mk _ ⟨m, x, a⟩), e) =
      levelValue A (Quot.mk _ ⟨m, fun i => (sliceMap n e).hom.toFun (x i), a⟩) := by
  refine congrArg (fun b => Quot.mk _ (some b)) ?_
  change (A.obj _).map (𝟙 k) ((A.map (sliceMap n e)).app k ((A.map (tupleMap x)).app k a)) =
    (A.map (tupleMap _)).app k a
  rw [← map_tupleMap, A.map_comp, (A.obj _).map_id]
  rfl

end Checks.Spectra
