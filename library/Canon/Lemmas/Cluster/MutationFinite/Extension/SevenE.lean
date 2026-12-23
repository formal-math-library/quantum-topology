import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type `E₇` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches `E₈` or affine `E₇` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[-1, 0]`. -/
def extTreeSevenEPart1 : ExtTree :=
  .branch
    (.big [0, 1, 2, 7] [1, 2] 3 0)
    (.branch
      (.big [2, 3, 7] [1] 2 0)
      (.big [0, 1, 2, 3, 7] [1, 2, 3] 4 0)
      (.big [0, 1, 2, 3, 7] [1, 2, 3, 0, 4] 3 0)
      (.big [0, 1, 2, 3, 7] [1, 2, 4] 3 0)
      (.big [2, 3, 7] [2] 1 0))
    (.branch
      (.big [2, 3, 7] [1, 2] 1 0)
      (.branch
        (.big [3, 4, 7] [1] 2 0)
        (.big [2, 3, 4, 7] [2, 1, 3] 1 0)
        (.branch
          (.big [3, 4, 5, 7] [1, 2] 3 0)
          (.big [2, 3, 4, 5, 7] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [2, 3, 6, 7] [1, 2] 3 0)
            (.big [0, 1, 2, 3, 6, 7] [1, 2, 3, 4] 5 0)
            (.big [0, 1, 2, 3, 4, 7] [2, 3, 1, 4, 5, 0] 5 1)
            (.big [0, 1, 2, 3, 6, 7] [1, 2, 3, 5] 4 0)
            (.big [2, 3, 6, 7] [1, 3] 2 0))
          (.big [2, 3, 4, 5, 7] [2, 4, 1, 3] 1 0)
          (.big [3, 4, 5, 7] [1, 3] 2 0))
        (.big [2, 3, 4, 7] [3, 1, 2] 1 0)
        (.big [3, 4, 7] [2] 1 0))
      (.branch
        (.big [3, 4, 7] [1, 2] 1 0)
        (.branch
          (.big [4, 5, 7] [1] 2 0)
          (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [1, 2, 3, 4, 5] 6 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 1, 4, 5, 0, 6] 5 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [1, 2, 3, 4, 6] 5 0)
            (.big [4, 6, 7] [2, 1] 2 0))
          (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
          (.big [4, 5, 7] [2] 1 0))
        (.branch
          (.big [4, 5, 7] [1, 2] 1 0)
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 6, 7] [2, 4, 1, 5, 3, 0] 5 1)
            (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 5, 3, 1, 7, 0, 7] 6 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7] [4, 7, 2, 1, 5, 3] 6 0)
            (.big [5, 6, 7] [2, 1] 2 0))
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [1, 4, 5, 2, 6, 0, 3] 6 2)
            (.next .affineE₇ [1, 0, 7] [2, 6, 0, 7, 1, 3, 4, 5])
            (.big [0, 1, 2, 3, 6, 7] [2, 3, 1, 5, 4, 0] 4 2)
            (.big [0, 6, 7] [2, 1] 2 0))
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 5, 6, 7] [1, 2, 4, 5, 0] 5 3)
            (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 7, 3, 1, 5, 0, 5] 6 0)
            (.big [0, 1, 2, 5, 6, 7] [2, 1, 5, 3, 0, 4] 3 0)
            (.big [0, 6, 7] [2, 1] 2 0))
          (.big [0, 5, 7] [2, 1] 2 0))
        (.branch
          (.big [0, 5, 7] [0, 2, 1] 2 0)
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [1, 2, 3, 5, 6] 4 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 1, 6, 4, 0, 4] 5 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [3, 6, 2, 1, 5, 4] 6 0)
            (.big [5, 6, 7] [2, 1] 2 0))
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [1, 2, 3, 5, 6] 4 0)
            (.big [0, 1, 2, 3, 4, 5, 7] [1, 6, 4, 2, 0, 3, 4] 5 3)
            (.big [0, 1, 2, 4, 6, 7] [2, 5, 1, 3, 0, 4] 3 0)
            (.big [0, 6, 7] [2, 1] 2 0))
          (.big [0, 4, 5, 7] [1, 3, 2] 3 0)
          (.big [4, 5, 7] [0] 2 1))
        (.big [0, 4, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 4, 7] [0, 2, 1] 2 0)
        (.branch
          (.big [4, 5, 7] [1] 2 0)
          (.big [0, 4, 5, 7] [0, 2, 3, 1] 3 0)
          (.branch
            (.big [2, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 6, 7] [1, 2, 4, 5] 3 0)
            (.big [0, 1, 2, 3, 6, 7] [2, 4, 1, 5, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 6, 7] [1, 2, 0, 3, 4] 5 0)
            (.big [4, 6, 7] [2, 1] 2 0))
          (.big [0, 4, 5, 7] [1, 2, 3, 1] 3 0)
          (.big [4, 5, 7] [2] 1 0))
        (.big [0, 1, 2, 3, 4, 7] [1, 2, 5, 3, 0] 4 3)
        (.big [0, 3, 4, 7] [1, 3, 2] 3 0)
        (.big [3, 4, 7] [0] 2 1))
      (.big [0, 3, 7] [2, 1] 2 0))
    (.branch
      (.big [0, 3, 7] [0, 2, 1] 2 0)
      (.branch
        (.big [3, 4, 7] [1] 2 0)
        (.big [0, 3, 4, 7] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [3, 4, 5, 7] [1, 2] 3 0)
          (.big [0, 3, 4, 5, 7] [0, 2, 3, 4, 1] 4 0)
          (.branch
            (.big [0, 6, 7] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [3, 5, 1, 2, 6, 4, 0] 6 2)
            (.big [0, 1, 2, 6, 7] [1, 4, 2, 0] 3 2)
            (.big [0, 1, 2, 6, 7] [1, 2, 4] 3 0)
            (.big [2, 6, 7] [0] 2 1))
          (.big [0, 1, 2, 5, 7] [1, 2, 0, 4, 2] 4 3)
          (.big [3, 4, 5, 7] [1, 3] 2 0))
        (.big [0, 3, 4, 7] [1, 2, 3, 1] 3 0)
        (.big [3, 4, 7] [2] 1 0))
      (.big [0, 1, 2, 3, 7] [1, 4, 2, 0] 3 2)
      (.big [0, 1, 2, 3, 7] [1, 2, 4] 3 0)
      (.big [2, 3, 7] [0] 2 1))
    (.big [0, 1, 2, 7] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[-1, 0]` is correct. -/
theorem check_extTreeSevenEPart1 :
    extTreeSevenEPart1.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [-1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1, 1]`. -/
def extTreeSevenEPart2 : ExtTree :=
  .branch
    (.big [0, 1, 2, 7] [0, 3, 1] 2 0)
    (.branch
      (.big [2, 3, 7] [1] 2 0)
      (.big [0, 1, 3, 7] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [2, 3, 4, 7] [1, 2] 3 0)
        (.big [0, 1, 4, 7] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [4, 5, 7] [1, 2] 1 0)
          (.big [0, 1, 5, 7] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [2, 6, 7] [1] 2 0)
            (.big [0, 1, 6, 7] [0, 1, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 5, 6, 1, 4, 2, 0] 2 1)
            (.big [0, 1, 6, 7] [1, 0, 3, 1] 3 2)
            (.big [2, 6, 7] [2] 1 0))
          (.big [0, 1, 5, 7] [1, 0, 3, 1] 3 2)
          (.big [2, 5, 7] [2, 1] 2 0))
        (.big [0, 1, 4, 7] [1, 0, 3, 1] 3 2)
        (.big [2, 3, 4, 7] [1, 3] 2 0))
      (.big [0, 1, 3, 7] [1, 0, 3, 1] 3 2)
      (.big [2, 3, 7] [2] 1 0))
    (.big [0, 1, 2, 7] [3, 1, 0] 2 1)
    (.big [0, 1, 2, 7] [1, 3] 2 0)
    (.big [1, 2, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[-1, 1]` is correct. -/
theorem check_extTreeSevenEPart2 :
    extTreeSevenEPart2.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [-1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[-1]`. -/
def extTreeSevenEPart3 : ExtTree :=
  .branch
    (.big [0, 1, 7] [1] 2 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [1, 2] 3 0)
      (.big [0, 1, 2, 7] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 7] [1, 3] 2 0)
      (.big [1, 2, 7] [2] 1 0))
    extTreeSevenEPart1
    extTreeSevenEPart2
    (.big [0, 1, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1]` is correct. -/
theorem check_extTreeSevenEPart3 :
    extTreeSevenEPart3.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [-1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeSevenEPart1
    check_extTreeSevenEPart2
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, -1]`. -/
def extTreeSevenEPart4 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1] 2 0)
    (.big [0, 1, 2, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 2, 3, 7] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 7] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [3, 4, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 7] [2, 3, 4, 1, 5] 1 0)
        (.branch
          (.big [4, 5, 7] [1, 2] 1 0)
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [0, 1, 2, 6, 7] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 7] [2, 1, 4, 5, 3, 6, 0] 6 1)
            (.big [0, 1, 2, 6, 7] [2, 4, 1, 3] 1 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [0, 1, 2, 6, 7] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 4, 6, 7] [2, 1, 4, 6, 3, 5, 0, 1, 0] 4 1)
            (.big [0, 1, 2, 6, 7] [2, 4, 1, 3] 1 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [0, 1, 2, 6, 7] [2, 3, 1, 4] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 7] [4, 2, 3, 1, 5, 0, 6] 5 1)
            (.big [0, 1, 2, 6, 7] [2, 4, 1, 3] 1 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.big [1, 5, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 4, 7] [2, 3, 5, 1, 4] 1 0)
        (.big [1, 4, 7] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 7] [2, 4, 1, 3] 1 0)
      (.big [1, 2, 3, 7] [1, 3] 2 0))
    (.big [0, 1, 2, 7] [3, 1, 2] 1 0)
    (.big [1, 2, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeSevenEPart4 :
    extTreeSevenEPart4.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeSevenEPart5 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1] 2 0)
    (.big [1, 2, 3, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [2, 3, 4, 7] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 7] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 7] [2, 3, 4, 1, 5] 1 0)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 5, 4, 7, 6, 3, 1, 2] 1 0)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 7] [2, 3, 5, 1, 4] 1 0)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 7] [2, 4, 1, 3] 1 0)
      (.big [2, 3, 4, 7] [1, 3] 2 0))
    (.big [1, 2, 3, 7] [3, 1, 2] 1 0)
    (.big [2, 3, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeSevenEPart5 :
    extTreeSevenEPart5.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeSevenEPart6 : ExtTree :=
  .branch
    (.big [3, 4, 7] [1] 2 0)
    (.big [2, 3, 4, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 4, 5, 7] [1, 2] 3 0)
      (.big [2, 3, 4, 5, 7] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [2, 3, 6, 7] [1, 2] 3 0)
        (.big [1, 2, 3, 6, 7] [2, 3, 1, 4] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7] [2, 1, 3, 4, 6, 5, 0, 1] 4 0)
        (.big [1, 2, 3, 6, 7] [2, 4, 1, 3] 1 0)
        (.big [2, 3, 6, 7] [1, 3] 2 0))
      (.big [2, 3, 4, 5, 7] [2, 4, 1, 3] 1 0)
      (.big [3, 4, 5, 7] [1, 3] 2 0))
    (.big [2, 3, 4, 7] [3, 1, 2] 1 0)
    (.big [3, 4, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeSevenEPart6 :
    extTreeSevenEPart6.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeSevenEPart7 : ExtTree :=
  .branch
    (.big [3, 4, 7] [1, 2] 1 0)
    (.branch
      (.big [4, 5, 7] [1] 2 0)
      (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7] [2, 3, 4, 1, 5] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [4, 3, 2, 4, 1, 5, 7, 6, 1, 0] 2 1)
        (.big [1, 2, 3, 4, 6, 7] [2, 3, 5, 1, 4] 1 0)
        (.big [4, 6, 7] [2, 1] 2 0))
      (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
      (.big [4, 5, 7] [2] 1 0))
    (.branch
      (.big [4, 5, 7] [1, 2] 1 0)
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7] [4, 5, 1, 3, 6, 0, 2] 6 1)
        (.next .E₈ [] [0, 1, 2, 3, 4, 5, 7, 6])
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 7, 4, 5, 3, 1, 6] 1 0)
        (.big [5, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 6, 1, 3, 7, 2, 1, 0, 4, 5, 3, 2] 3 0)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [6, 2, 4, 1, 6, 3, 7, 0, 6, 5, 2, 4, 0] 6 2)
        (.big [2, 6, 7] [0, 1, 2] 1 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 7, 3, 6, 1, 5] 1 0)
        (.next .E₈ [7] [0, 1, 2, 3, 4, 5, 7, 6])
        (.big [1, 2, 3, 4, 5, 6, 7] [5, 1, 3, 6, 0, 2, 4, 5, 4] 5 0)
        (.big [2, 6, 7] [0, 1, 2] 1 0))
      (.big [4, 5, 7] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [5, 6, 7] [0, 2] 1 0)
        (.big [5, 6, 7] [0, 2, 0] 2 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 2, 4, 1, 7, 5, 7, 6, 1, 2, 0] 6 2)
        (.big [5, 6, 7] [2, 0] 2 1)
        (.big [5, 6, 7] [2] 1 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7] [2, 4, 5, 1, 3] 1 0)
        (.next .E₈ [7] [0, 1, 2, 3, 4, 7, 5, 6])
        (.big [1, 2, 3, 4, 6, 7] [2, 1, 3, 0, 4, 5, 1] 5 3)
        (.big [5, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7] [2, 4, 5, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 3, 1, 7, 5, 6, 1, 0, 2, 4, 1] 6 2)
        (.big [2, 3, 4, 5, 6, 7] [4, 0, 1, 5, 2, 4] 3 2)
        (.big [2, 6, 7] [0, 1, 2] 1 0))
      (.big [3, 4, 5, 7] [1, 0, 2, 3] 2 0)
      (.big [4, 5, 7] [0] 2 1))
    (.big [3, 4, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeSevenEPart7 :
    extTreeSevenEPart7.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeSevenEPart8 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 7] [1] 2 0)
      (.big [4, 5, 7] [1] 2 0)
      (.big [4, 5, 7] [1, 0, 2] 1 0)
      (.big [4, 5, 7] [2] 1 0)
      (.big [4, 5, 7] [2] 1 0))
    (.branch
      (.big [4, 5, 7] [1] 2 0)
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [4, 5, 6, 7] [1, 0, 3, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 5, 3, 1, 7, 4, 6, 1, 2, 0] 6 2)
        (.big [4, 5, 6, 7] [1, 3, 0] 3 2)
        (.big [4, 5, 6, 7] [1, 3] 2 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 6, 7] [3, 4, 1, 2] 1 0)
        (.next .E₈ [7] [0, 1, 2, 3, 7, 4, 5, 6])
        (.big [1, 2, 3, 6, 7] [1, 2, 0, 4, 3, 2] 3 1)
        (.big [4, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [4, 5, 6, 7] [0, 1, 3, 0] 3 2)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 3, 7, 1, 2, 5, 4, 1, 6, 7, 0] 7 4)
        (.big [4, 5, 6, 7] [1, 0, 3, 1] 3 2)
        (.big [4, 6, 7] [2, 1] 2 0))
      (.big [4, 5, 7] [2] 1 0))
    (.branch
      (.big [4, 5, 7] [1, 2] 1 0)
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 6, 7] [3, 4, 1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 1, 6, 5, 2, 4, 0, 3, 6] 4 0)
        (.big [2, 3, 5, 6, 7] [0, 1, 3, 4, 0] 4 2)
        (.big [5, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [1, 2, 3, 6, 7] [3, 4, 1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 2, 4, 1, 7, 6, 4, 3, 0] 6 5)
        (.big [1, 2, 3, 4, 6, 7] [2, 1, 5, 0, 3, 4] 2 0)
        (.big [2, 3, 6, 7] [0, 1, 2] 3 0))
      (.branch
        (.big [2, 6, 7] [1, 2] 1 0)
        (.big [2, 3, 4, 5, 6, 7] [1, 2, 4, 5] 3 0)
        (.big [2, 3, 4, 5, 7] [1, 0, 2, 4, 3] 4 1)
        (.big [2, 3, 4, 5, 7] [1, 0, 2, 4, 3] 4 1)
        (.big [2, 3, 6, 7] [0, 1, 2] 3 0))
      (.big [3, 4, 5, 7] [0, 1] 3 2))
    (.big [2, 3, 4, 7] [1, 0, 2, 3] 2 0)
    (.big [3, 4, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeSevenEPart8 :
    extTreeSevenEPart8.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeSevenEPart9 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1, 2] 1 0)
    extTreeSevenEPart6
    extTreeSevenEPart7
    extTreeSevenEPart8
    (.big [2, 3, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeSevenEPart9 :
    extTreeSevenEPart9.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart6
    check_extTreeSevenEPart7
    check_extTreeSevenEPart8
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeSevenEPart10 : ExtTree :=
  .branch
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [3, 4, 7] [1] 2 0)
      (.big [3, 4, 7] [1, 0, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [3, 4, 5, 7] [1, 2] 3 0)
        (.big [3, 4, 5, 7] [1, 2, 0, 3] 2 0)
        (.big [3, 4, 5, 7] [1, 3] 2 0)
        (.big [4, 5, 7] [2] 1 0))
      (.branch
        (.big [3, 4, 5, 7] [1, 2] 3 0)
        (.branch
          (.big [2, 3, 6, 7] [1, 2, 3] 2 0)
          (.big [2, 3, 4, 5, 6, 7] [2, 3, 4, 1, 5] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 1, 7, 5, 3, 6, 0] 6 1)
          (.big [2, 5, 6, 7] [0, 3, 2] 3 1)
          (.big [2, 6, 7] [0] 2 1))
        (.branch
          (.big [2, 3, 6, 7] [1, 2, 3] 2 0)
          (.next .affineE₇ [7, 2, 1, 0] [7, 6, 0, 1, 2, 3, 4, 5])
          (.next .E₈ [7] [0, 1, 2, 7, 3, 4, 5, 6])
          (.big [1, 2, 6, 7] [1, 0, 2, 3] 2 0)
          (.big [2, 6, 7] [0] 2 1))
        (.branch
          (.big [5, 6, 7] [2, 1] 2 0)
          (.big [2, 3, 4, 5, 6, 7] [4, 5, 2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 3, 1, 5, 0, 7, 6, 5] 6 1)
          (.big [1, 2, 6, 7] [1, 0, 2, 3] 2 0)
          (.big [2, 6, 7] [0] 2 1))
        (.big [3, 4, 5, 7] [1, 3] 2 0))
      (.branch
        (.big [2, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [4, 6, 7] [2, 1] 2 0)
          (.big [3, 4, 6, 7] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 1, 4, 5, 0, 6, 1] 6 5)
          (.big [2, 5, 6, 7] [0, 3, 2] 3 1)
          (.big [2, 6, 7] [0] 2 1))
        (.big [3, 4, 5, 7] [3, 1, 0] 2 1)
        (.big [3, 4, 5, 7] [1, 3] 2 0)
        (.big [4, 5, 7] [0] 2 1))
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
        (.branch
          (.big [4, 6, 7] [0, 2, 1] 2 0)
          (.next .E₈ [7, 2, 1, 0, 3, 6] [6, 7, 0, 1, 2, 4, 5, 3])
          (.big [0, 1, 2, 3, 6, 7] [2, 1, 4, 5, 1, 3, 5] 3 0)
          (.big [2, 4, 6, 7] [0, 3, 2] 3 1)
          (.big [2, 6, 7] [0] 2 1))
        (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
        (.big [4, 5, 7] [2] 1 0))
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 7] [0, 2, 1] 2 0)
          (.next .affineE₇ [7, 5, 4, 2, 1, 0] [4, 3, 0, 1, 2, 5, 7, 6])
          (.big [0, 1, 2, 3, 6, 7] [2, 5, 4, 3, 1, 5] 1 0)
          (.big [2, 5, 6, 7] [0, 3, 2] 3 1)
          (.big [2, 6, 7] [0] 2 1))
        (.branch
          (.big [0, 1, 2, 3, 6, 7] [2, 4, 5, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 4, 1, 3, 6, 7, 0, 4, 1, 5, 3] 7 1)
          (.big [0, 1, 2, 3, 6, 7] [2, 1, 3, 4, 5, 0, 1] 5 4)
          (.big [1, 2, 3, 6, 7] [1, 0, 2, 3] 4 0)
          (.big [2, 6, 7] [0] 2 1))
        (.branch
          (.big [5, 6, 7] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 7] [1, 3, 2, 5, 0, 4] 5 2)
          (.big [1, 2, 3, 4, 5, 7] [1, 3, 2, 5, 0, 4] 5 2)
          (.big [1, 2, 3, 6, 7] [1, 0, 2, 3] 4 0)
          (.big [2, 6, 7] [0] 2 1))
        (.big [2, 3, 4, 5, 7] [0, 1, 2] 4 3))
      (.big [1, 2, 3, 4, 7] [1, 0, 2, 4, 3] 4 1)
      (.big [2, 3, 4, 7] [0, 1] 3 2))
    (.big [1, 2, 3, 7] [1, 0, 2, 3] 2 0)
    (.big [2, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeSevenEPart10 :
    extTreeSevenEPart10.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeSevenEPart11 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1, 2] 1 0)
    extTreeSevenEPart5
    extTreeSevenEPart9
    extTreeSevenEPart10
    (.big [1, 2, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeSevenEPart11 :
    extTreeSevenEPart11.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart5
    check_extTreeSevenEPart9
    check_extTreeSevenEPart10
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]`. -/
def extTreeSevenEPart12 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1] 2 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [2, 3, 4, 7] [1, 2] 3 0)
      (.big [2, 3, 4, 7] [1, 2, 0, 3] 2 0)
      (.big [2, 3, 4, 7] [1, 3] 2 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [2, 3, 4, 7] [1, 2] 3 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [2, 3, 4, 5, 7] [1, 2, 3] 4 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 3, 4, 6, 7] [1, 2, 3] 4 0)
          (.big [2, 3, 4, 5, 7] [1, 2, 3, 0, 4] 3 0)
          (.big [2, 3, 4, 6, 7] [1, 2, 4] 3 0)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 3, 4, 5, 7] [1, 2, 4] 3 0)
        (.big [4, 5, 7] [2] 1 0))
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 3, 4, 5, 6, 7] [1, 2, 3, 4] 5 0)
          (.big [2, 3, 4, 5, 6, 7] [3, 1, 4, 2, 0, 5] 4 0)
          (.big [2, 5, 6, 7] [0, 2, 3, 0] 3 1)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 3, 6, 7] [1, 2, 0, 3] 1 0)
          (.next .affineE₇ [1, 0] [2, 6, 0, 1, 7, 3, 4, 5])
          (.big [2, 3, 6, 7] [1, 3, 0, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 5, 6, 7] [2, 3, 0] 3 1)
          (.big [2, 3, 4, 5, 6, 7] [1, 2, 5, 4, 0, 3] 4 0)
          (.big [2, 3, 6, 7] [1, 3, 0, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [1, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 3, 4, 6, 7] [1, 3, 4] 2 0)
          (.big [2, 3, 4, 6, 7] [3, 4, 1, 0, 2] 3 0)
          (.big [2, 5, 6, 7] [0, 2, 3, 0] 3 1)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 3, 4, 5, 7] [1, 4, 2, 0] 3 2)
        (.big [2, 3, 4, 5, 7] [1, 2, 4] 3 0)
        (.big [4, 5, 7] [0] 2 1))
      (.big [2, 3, 4, 7] [1, 3] 2 0))
    (.branch
      (.big [1, 4, 7] [2, 1] 2 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [1, 4, 5, 7] [2, 3, 1] 3 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [2, 3, 6, 7] [2, 3] 1 0)
          (.big [2, 3, 6, 7] [2, 3, 0, 1] 2 0)
          (.big [2, 3, 6, 7] [0, 1, 2] 3 0)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 3, 5, 7] [1, 0, 3, 1] 3 2)
        (.big [4, 5, 7] [2] 1 0))
      (.big [2, 3, 4, 7] [3, 1, 0] 2 1)
      (.big [2, 3, 4, 7] [1, 3] 2 0)
      (.big [3, 4, 7] [0] 2 1))
    (.big [2, 3, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]` is correct. -/
theorem check_extTreeSevenEPart12 :
    extTreeSevenEPart12.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]`. -/
def extTreeSevenEPart13 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [2, 3, 4, 7] [2, 1, 3] 1 0)
      (.branch
        (.big [3, 4, 5, 7] [1, 2] 3 0)
        (.big [2, 3, 4, 5, 7] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 3, 6, 7] [1, 2] 3 0)
          (.big [2, 3, 4, 6, 7] [1, 2, 3, 0, 4] 2 0)
          (.next .E₈ [0, 1, 6, 7, 0] [6, 2, 7, 0, 3, 4, 5, 1])
          (.big [0, 1, 2, 6, 7] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.big [2, 3, 4, 5, 7] [2, 4, 1, 3] 1 0)
        (.big [3, 4, 5, 7] [1, 3] 2 0))
      (.big [2, 3, 4, 7] [3, 1, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [2, 3, 4, 5, 6, 7] [4, 2, 5, 0, 1, 5] 3 1)
          (.next .affineE₇ [4, 5, 7, 3, 1, 0, 4] [3, 7, 0, 1, 5, 4, 2, 6])
          (.big [1, 2, 4, 6, 7] [0, 1, 4, 3] 4 2)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
        (.big [4, 5, 7] [2] 1 0))
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.next .affineE₇ [1, 7, 5, 2, 0, 1, 3, 5] [1, 5, 0, 2, 4, 3, 7, 6])
          (.big [0, 1, 2, 3, 4, 6, 7] [1, 2, 0, 3, 5, 4, 6, 0] 6 4)
          (.big [1, 2, 5, 6, 7] [0, 1, 4, 3] 4 2)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.next .E₈ [7, 6] [0, 1, 6, 2, 3, 4, 5, 7])
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [1, 2, 3, 7, 0, 4, 5, 6, 3] 7 6)
          (.big [0, 1, 2, 6, 7] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [1, 4, 3, 2, 6, 5, 6] 5 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [2, 1, 4, 3, 6, 5, 6] 5 0)
          (.big [0, 1, 2, 6, 7] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.big [1, 5, 7] [0, 2, 1] 2 0))
      (.branch
        (.big [1, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 7] [1, 3, 2, 5, 4, 5] 4 0)
          (.big [1, 2, 3, 4, 6, 7] [1, 0, 2, 4, 5, 3] 5 4)
          (.big [1, 2, 5, 6, 7] [0, 1, 4, 3] 4 2)
          (.big [1, 2, 6, 7] [0, 1] 3 2))
        (.big [1, 2, 3, 4, 5, 7] [0, 1, 2, 3, 5] 4 3)
        (.big [1, 2, 3, 4, 5, 7] [0, 1, 2, 3] 5 4)
        (.big [4, 5, 7] [0] 2 1))
      (.big [1, 2, 3, 4, 7] [0, 1, 2] 4 3))
    (.big [0, 1, 2, 3, 7] [1, 0, 2, 4, 3] 4 1)
    (.big [1, 2, 3, 7] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]` is correct. -/
theorem check_extTreeSevenEPart13 :
    extTreeSevenEPart13.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1]`. -/
def extTreeSevenEPart14 : ExtTree :=
  .branch
    (.branch
      (.big [2, 3, 7] [1] 2 0)
      (.big [2, 3, 7] [1] 2 0)
      (.big [2, 3, 7] [1, 0, 2] 1 0)
      (.big [2, 3, 7] [2] 1 0)
      (.big [2, 3, 7] [2] 1 0))
    extTreeSevenEPart12
    extTreeSevenEPart13
    (.big [0, 1, 2, 7] [1, 0, 2, 3] 2 0)
    (.big [1, 2, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeSevenEPart14 :
    extTreeSevenEPart14.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart12
    check_extTreeSevenEPart13
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeSevenEPart15 : ExtTree :=
  .branch
    (.big [0, 1, 7] [1, 2] 1 0)
    extTreeSevenEPart4
    extTreeSevenEPart11
    extTreeSevenEPart14
    (.big [0, 1, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeSevenEPart15 :
    extTreeSevenEPart15.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart4
    check_extTreeSevenEPart11
    check_extTreeSevenEPart14
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1]`. -/
def extTreeSevenEPart16 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1] 2 0)
    (.branch
      (.big [2, 3, 7] [1] 2 0)
      (.big [1, 2, 3, 7] [1, 2] 3 0)
      (.big [1, 2, 3, 7] [1, 2, 0, 3] 2 0)
      (.big [1, 2, 3, 7] [1, 3] 2 0)
      (.big [2, 3, 7] [2] 1 0))
    (.branch
      (.big [1, 2, 3, 7] [1, 2] 3 0)
      (.branch
        (.big [3, 4, 7] [1] 2 0)
        (.big [1, 2, 3, 4, 7] [1, 2, 3] 4 0)
        (.big [1, 2, 3, 4, 7] [1, 2, 3, 0, 4] 3 0)
        (.big [1, 2, 3, 4, 7] [1, 2, 4] 3 0)
        (.big [3, 4, 7] [2] 1 0))
      (.branch
        (.big [3, 4, 7] [1, 2] 1 0)
        (.branch
          (.big [4, 5, 7] [1] 2 0)
          (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 4, 6, 7] [1, 2, 3, 4] 5 0)
            (.big [1, 2, 3, 4, 5, 7] [3, 1, 2, 4, 0, 5] 4 0)
            (.big [1, 2, 3, 4, 6, 7] [1, 2, 3, 5] 4 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
          (.big [4, 5, 7] [2] 1 0))
        (.branch
          (.big [4, 5, 7] [1, 2] 1 0)
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 4, 5, 6, 7] [1, 2, 3, 4, 5] 6 0)
            (.big [1, 2, 3, 4, 5, 6, 7] [1, 3, 2, 4, 5, 0, 6] 5 0)
            (.big [1, 2, 5, 6, 7] [1, 0, 3, 4, 0] 4 2)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 6, 7] [1, 2, 3, 0, 4] 2 0)
            (.next .affineE₇ [1, 0, 7] [2, 6, 0, 1, 7, 3, 4, 5])
            (.big [1, 2, 3, 6, 7] [1, 2, 4, 0, 3] 2 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 5, 6, 7] [1, 3, 4, 0] 4 2)
            (.big [1, 2, 3, 4, 5, 6, 7] [1, 3, 6, 5, 2, 0, 4] 5 0)
            (.big [1, 2, 3, 6, 7] [1, 2, 4, 0, 3] 2 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.big [1, 5, 7] [2, 1] 2 0))
        (.branch
          (.big [0, 5, 7] [2, 1] 2 0)
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 4, 6, 7] [1, 2, 4, 5] 3 0)
            (.big [1, 2, 3, 4, 6, 7] [1, 5, 2, 3, 0, 3] 4 0)
            (.big [1, 2, 5, 6, 7] [1, 0, 3, 4, 0] 4 2)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 4, 6, 7] [1, 2, 4, 5] 3 0)
            (.big [1, 2, 3, 4, 5, 7] [1, 2, 5, 3, 0] 4 3)
            (.big [1, 2, 3, 4, 6, 7] [1, 2, 0, 3, 4] 5 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.big [1, 4, 5, 7] [1, 3, 2] 3 0)
          (.big [4, 5, 7] [0] 2 1))
        (.big [1, 4, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 4, 7] [2, 1] 2 0)
        (.branch
          (.big [4, 5, 7] [1] 2 0)
          (.big [0, 4, 5, 7] [2, 3, 1] 3 0)
          (.branch
            (.big [1, 2, 6, 7] [1, 2] 3 0)
            (.big [1, 2, 3, 6, 7] [1, 3, 4] 2 0)
            (.big [1, 2, 3, 6, 7] [1, 3, 4, 0, 2] 3 0)
            (.big [1, 2, 3, 6, 7] [1, 0, 2, 3] 4 0)
            (.big [1, 2, 6, 7] [1, 3] 2 0))
          (.big [1, 4, 5, 7] [1, 2, 3, 1] 3 0)
          (.big [4, 5, 7] [2] 1 0))
        (.big [1, 2, 3, 4, 7] [1, 4, 2, 0] 3 2)
        (.big [1, 2, 3, 4, 7] [1, 2, 4] 3 0)
        (.big [3, 4, 7] [0] 2 1))
      (.big [1, 2, 3, 7] [1, 3] 2 0))
    (.branch
      (.big [0, 3, 7] [2, 1] 2 0)
      (.branch
        (.big [3, 4, 7] [1] 2 0)
        (.big [0, 3, 4, 7] [2, 3, 1] 3 0)
        (.branch
          (.big [3, 4, 5, 7] [1, 2] 3 0)
          (.big [1, 2, 5, 7] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [0, 6, 7] [2, 1] 2 0)
            (.big [1, 2, 3, 4, 6, 7] [2, 5, 3, 1, 0, 4, 5] 4 2)
            (.big [1, 2, 6, 7] [3, 1, 0] 2 1)
            (.big [1, 2, 6, 7] [1, 3] 2 0)
            (.big [2, 6, 7] [0] 2 1))
          (.big [1, 2, 5, 7] [1, 0, 3, 1] 3 2)
          (.big [3, 4, 5, 7] [1, 3] 2 0))
        (.big [1, 2, 4, 7] [1, 0, 3, 1] 3 2)
        (.big [3, 4, 7] [2] 1 0))
      (.big [1, 2, 3, 7] [3, 1, 0] 2 1)
      (.big [1, 2, 3, 7] [1, 3] 2 0)
      (.big [2, 3, 7] [0] 2 1))
    (.big [1, 2, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeSevenEPart16 :
    extTreeSevenEPart16.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]`. -/
def extTreeSevenEPart17 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1] 2 0)
    (.big [1, 2, 3, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [2, 3, 4, 7] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 7] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 7] [1, 3, 4, 2, 5, 0] 5 1)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7] [2, 1, 3, 5, 6, 4, 0, 1] 4 0)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.branch
          (.big [2, 6, 7] [1] 2 0)
          (.big [1, 2, 6, 7] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 7] [5, 3, 2, 1, 4] 1 0)
          (.big [1, 2, 6, 7] [3, 1, 2] 1 0)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 7] [2, 4, 1, 3] 1 0)
      (.big [2, 3, 4, 7] [1, 3] 2 0))
    (.big [1, 2, 3, 7] [3, 1, 2] 1 0)
    (.big [2, 3, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]` is correct. -/
theorem check_extTreeSevenEPart17 :
    extTreeSevenEPart17.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]`. -/
def extTreeSevenEPart18 : ExtTree :=
  .branch
    (.big [2, 3, 7] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [2, 3, 4, 7] [2, 1, 3] 1 0)
      (.branch
        (.big [3, 4, 5, 7] [1, 2] 3 0)
        (.big [2, 3, 4, 5, 7] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 3, 6, 7] [1, 2] 3 0)
          (.big [1, 2, 3, 6, 7] [2, 3, 1, 4] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7] [2, 6, 1, 3, 6, 5, 3, 0, 5] 4 0)
          (.big [1, 2, 3, 6, 7] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 6, 7] [1, 3] 2 0))
        (.big [2, 3, 4, 5, 7] [2, 4, 1, 3] 1 0)
        (.big [3, 4, 5, 7] [1, 3] 2 0))
      (.big [2, 3, 4, 7] [3, 1, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [3, 4, 5, 7] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7] [3, 2, 4, 1, 5] 1 0)
          (.next .affineE₇ [2, 1, 0, 7, 3, 6] [7, 3, 0, 1, 2, 6, 4, 5])
          (.big [0, 1, 2, 4, 6, 7] [0, 1, 2, 5, 4] 5 3)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [3, 4, 5, 7] [3, 1, 2] 1 0)
        (.big [4, 5, 7] [2] 1 0))
      (.branch
        (.big [4, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7] [5, 1, 4, 3, 6, 2, 1] 2 0)
          (.next .E₈ [1, 0, 6, 7, 5, 4] [6, 2, 4, 5, 7, 0, 1, 3])
          (.big [0, 1, 2, 5, 6, 7] [0, 1, 2, 5, 4] 5 3)
          (.big [5, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.next .E₈ [6, 7, 0, 1] [6, 7, 0, 2, 3, 4, 5, 1])
          (.next .affineE₇ [1, 0, 7] [2, 6, 7, 0, 1, 3, 4, 5])
          (.big [0, 1, 2, 3, 6, 7] [2, 0, 3, 1, 4, 5] 4 2)
          (.big [0, 1, 2, 6, 7] [0, 1, 2] 4 3))
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7] [5, 2, 6, 1, 3, 4, 0] 4 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 0, 4, 3, 1, 5, 7, 5] 7 6)
          (.big [0, 1, 2, 3, 6, 7] [2, 0, 4, 5, 1, 4] 3 1)
          (.big [0, 1, 2, 6, 7] [0, 1, 2] 4 3))
        (.big [0, 5, 7] [0, 2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7] [5, 4, 2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 6, 7] [2, 0, 3, 1, 4, 6, 4] 6 5)
          (.big [0, 1, 2, 5, 6, 7] [0, 1, 2, 5, 4] 5 3)
          (.big [5, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7] [2, 1, 5, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [2, 3, 1, 0, 4, 6] 5 4)
          (.big [0, 1, 2, 3, 4, 6, 7] [2, 1, 3, 0, 4, 6] 5 4)
          (.big [0, 1, 2, 6, 7] [0, 1, 2] 4 3))
        (.big [0, 4, 5, 7] [0, 1, 3, 2] 3 0)
        (.big [4, 5, 7] [0] 2 1))
      (.big [0, 4, 7] [0, 2, 1] 2 0))
    (.branch
      (.big [0, 4, 7] [2, 1] 2 0)
      (.branch
        (.big [4, 5, 7] [1] 2 0)
        (.big [0, 4, 5, 7] [2, 3, 1] 3 0)
        (.branch
          (.big [2, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 3, 6, 7] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 6, 7] [2, 0, 1, 3, 5, 3] 5 4)
          (.big [0, 1, 2, 3, 6, 7] [0, 1, 2, 3, 4] 5 2)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 4, 5, 7] [2, 1, 3, 2] 3 0)
        (.big [4, 5, 7] [2] 1 0))
      (.big [0, 1, 2, 3, 4, 7] [0, 1, 2, 3, 5] 4 3)
      (.big [0, 1, 2, 3, 4, 7] [0, 1, 2, 3] 5 4)
      (.big [3, 4, 7] [0] 2 1))
    (.big [0, 1, 2, 3, 7] [0, 1, 2] 4 3)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]` is correct. -/
theorem check_extTreeSevenEPart18 :
    extTreeSevenEPart18.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]`. -/
def extTreeSevenEPart19 : ExtTree :=
  .branch
    (.big [0, 3, 7] [2, 1] 2 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [0, 3, 4, 7] [2, 3, 1] 3 0)
      (.branch
        (.big [3, 4, 5, 7] [1, 2] 3 0)
        (.big [0, 1, 2, 5, 7] [0, 1, 4, 2] 4 3)
        (.branch
          (.big [0, 6, 7] [2, 1] 2 0)
          (.next .affineE₇ [3, 4, 6, 2, 5, 7, 0, 1, 2, 3] [1, 2, 7, 0, 4, 3, 5, 6])
          (.big [0, 1, 2, 6, 7] [0, 1, 2, 4] 3 2)
          (.big [0, 1, 2, 6, 7] [0, 1, 2] 4 3)
          (.big [2, 6, 7] [0] 2 1))
        (.big [0, 1, 2, 5, 7] [0, 1, 2, 4, 2] 4 3)
        (.big [3, 4, 5, 7] [1, 3] 2 0))
      (.big [0, 3, 4, 7] [2, 1, 3, 2] 3 0)
      (.big [3, 4, 7] [2] 1 0))
    (.big [0, 1, 2, 3, 7] [0, 1, 2, 4] 3 2)
    (.big [0, 1, 2, 3, 7] [0, 1, 2] 4 3)
    (.big [2, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]` is correct. -/
theorem check_extTreeSevenEPart19 :
    extTreeSevenEPart19.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0]`. -/
def extTreeSevenEPart20 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1, 2] 1 0)
    extTreeSevenEPart17
    extTreeSevenEPart18
    extTreeSevenEPart19
    (.big [0, 1, 2, 7] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeSevenEPart20 :
    extTreeSevenEPart20.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart17
    check_extTreeSevenEPart18
    check_extTreeSevenEPart19
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 1]`. -/
def extTreeSevenEPart21 : ExtTree :=
  .branch
    (.big [0, 1, 2, 7] [0, 3] 2 1)
    (.branch
      (.big [2, 3, 7] [1] 2 0)
      (.big [0, 1, 2, 3, 7] [0, 3, 4] 2 1)
      (.branch
        (.big [0, 1, 4, 7] [0, 3] 2 1)
        (.big [0, 1, 4, 7] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 1, 5, 7] [0, 3] 2 1)
          (.big [0, 1, 5, 7] [0, 3, 1] 3 2)
          (.branch
            (.big [2, 6, 7] [1] 2 0)
            (.big [0, 1, 2, 6, 7] [0, 3, 4] 2 1)
            (.big [0, 1, 2, 3, 4, 6, 7] [0, 3, 2, 4, 1, 6, 5, 3] 5 2)
            (.big [0, 1, 6, 7] [0, 1, 3, 1] 3 2)
            (.big [2, 6, 7] [2] 1 0))
          (.big [0, 1, 5, 7] [0, 1, 3, 1] 3 2)
          (.big [2, 5, 7] [2, 1] 2 0))
        (.big [0, 1, 4, 7] [0, 1, 3, 1] 3 2)
        (.big [2, 3, 4, 7] [1, 3] 2 0))
      (.big [0, 1, 3, 7] [0, 1, 3, 1] 3 2)
      (.big [2, 3, 7] [2] 1 0))
    (.big [0, 1, 2, 7] [0, 1, 3] 2 1)
    (.big [0, 1, 2, 7] [0, 1] 3 2)
    (.big [1, 2, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeSevenEPart21 :
    extTreeSevenEPart21.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeSevenEPart22 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0, 2] 1 0)
      (.big [1, 2, 7] [2] 1 0)
      (.big [1, 2, 7] [2] 1 0))
    extTreeSevenEPart16
    extTreeSevenEPart20
    extTreeSevenEPart21
    (.big [0, 1, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeSevenEPart22 :
    extTreeSevenEPart22.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart16
    check_extTreeSevenEPart20
    check_extTreeSevenEPart21
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeSevenEPart23 : ExtTree :=
  .branch
    (.big [0, 1, 7] [2] 1 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [2, 3] 1 0)
      (.branch
        (.big [0, 3, 7] [2] 1 0)
        (.big [0, 3, 7] [2, 0] 2 1)
        (.branch
          (.big [0, 4, 7] [2] 1 0)
          (.big [0, 4, 7] [2, 0] 2 1)
          (.branch
            (.big [0, 5, 7] [2] 1 0)
            (.big [0, 5, 7] [2, 0] 2 1)
            (.branch
              (.big [0, 6, 7] [2] 1 0)
              (.big [0, 6, 7] [2, 0] 2 1)
              (.big [0, 1, 2, 3, 4, 6, 7] [2, 3, 0, 1, 4, 6, 0, 5, 3] 5 1)
              (.big [0, 6, 7] [0, 2, 0] 2 1)
              (.big [0, 6, 7] [0, 2] 1 0))
            (.big [0, 5, 7] [0, 2, 0] 2 1)
            (.big [0, 5, 7] [0, 2] 1 0))
          (.big [0, 4, 7] [0, 2, 0] 2 1)
          (.big [0, 4, 7] [0, 2] 1 0))
        (.big [0, 3, 7] [0, 2, 0] 2 1)
        (.big [0, 3, 7] [0, 2] 1 0))
      (.big [0, 2, 7] [0, 2, 0] 2 1)
      (.big [1, 2, 7] [2] 1 0))
    (.big [0, 1, 7] [0, 2] 1 0)
    (.big [0, 1, 7] [0] 2 1)
    (.big [0, 1, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeSevenEPart23 :
    extTreeSevenEPart23.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type `E₇`. -/
def extTreeSevenE : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 7] [1] 2 0)
      (.big [0, 1, 7] [1] 2 0)
      (.big [0, 1, 7] [1, 0, 2] 1 0)
      (.big [0, 1, 7] [2] 1 0)
      (.big [0, 1, 7] [2] 1 0))
    extTreeSevenEPart3
    extTreeSevenEPart15
    extTreeSevenEPart22
    extTreeSevenEPart23

/-- The certificate for the one-vertex extensions of type `E₇` is correct. -/
theorem check_extTreeSevenE :
    extTreeSevenE.check (repRows .E₇)
      (ExceptionalType.rank .E₇) [.E₈, .affineE₇] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenEPart3
    check_extTreeSevenEPart15
    check_extTreeSevenEPart22
    check_extTreeSevenEPart23

end Cluster.Quiv
